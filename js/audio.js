(window.KOB_FILES = window.KOB_FILES || {}).audio = '12';
/* ═══════════════════════════════════════════════════════════════════
   KING OF BEASTS — live concert audio engine (WebAudio)
   ────────────────────────────────────────────────────────────────────
   Build 13 · 真实演唱会现场感专项优化（二创版）
   · 真实采样观众（CC0 / CC-BY 现场录音）替换原白噪声人群声
   · HRTF 双耳空间化 + AudioListener 跟随相机（舞台/看台/内场分区定位）
   · 改进体育馆混响 IR（早反射 + 指数尾混响）
   · 观众反应跟随演出状态（energy / drop / 章节）动态触发
   · 素材未就绪时自动降级到程序化合成，保证任何时刻可发声
   · 对外接口与 build 12 完全兼容（enable / isOn / setVolume / sync / fx）
   ═══════════════════════════════════════════════════════════════════ */
(function () {
  'use strict';
  const A = {};
  window.KOBAudio = A;

  /* ── 音乐参数（保留 build 12 的 128 BPM A 小调网格，与灯光 beat 同步）── */
  const BEAT = 60 / 128, BAR = BEAT * 4;
  const ROOTS = [57, 53, 48, 55];
  const CHORDS = [[57, 60, 64], [53, 57, 60], [48, 52, 55], [55, 59, 62]];
  const LEAD = [69, 72, 76, 74, 72, 69, 67, 69, 64, 67, 69, 72, 74, 72, 69, 67];
  const mtof = (m) => 440 * Math.pow(2, (m - 69) / 12);
  const DROPS = [31.875, 43.125, 52.5, 95.625, 106.875, 112.5, 116.25];
  const RISERS = [[28.125, 31.875], [48.75, 52.5], [91.875, 95.625], [112.5, 116.25]];

  function section(t) {
    return {
      heart: t < 31.875,
      kick: t >= 22.5,
      four: t >= 31.875 && !(t >= 71.25 && t < 80.625),
      clap: t >= 31.875 && !(t >= 71.25 && t < 80.625),
      hats: t >= 31.875 && !(t >= 71.25 && t < 76),
      hat16: t >= 95.625 && t < 118.125,
      bass: t >= 31.875,
      pad: true,
      padOpen: Math.min(1, 0.15 + Math.max(0, (t - 11) / 20)),
      lead: (t >= 43.125 && t < 52.5) || (t >= 80.625 && t < 95.625) || (t >= 95.625 && t < 118.125),
      quiet: t >= 118.125 ? Math.max(0.35, 1 - (t - 118) / 20) : 1,
    };
  }

  /* ── 素材清单（真实现场录音；下载后由脚本重命名为这些简单文件名）────
     执照：Gregor Quendel《Free Crowd Cheering Sounds》CC-BY 4.0（署名）
          《Applause in a large hall》CC0 ───────────────────────────── */
  const ASSETS = {
    applause:  ['audio/applause-1.wav'],
    ambience:  ['audio/amb-1.mp3', 'audio/amb-2.mp3'],
    cheer:     ['audio/cheer-1.mp3', 'audio/cheer-2.mp3', 'audio/cheer-3.mp3', 'audio/cheer-4.mp3', 'audio/cheer-5.mp3'],
  };

  /* ── 状态 ────────────────────────────────────────────────────────── */
  let ctx = null;
  let master, comp, musicBus, musicEQ, musicPanner, duck, sfx, crowdBus, wet, conv;
  let noiseBuf = null;
  let enabled = false, vol = 0.8;
  let anchorCtx = 0, anchorShow = 0, speed = 1, playing = true;
  let schedUntil = 0, prevShow = 0;
  const live = [];
  let bufs = {};                 // id -> AudioBuffer[]
  let assetsReady = false, assetsStarted = false, assetError = false;
  let nextCheer = 0, nextApplause = 0;

  /* 观众分区位置（three.js 世界坐标，米，Y 向上；看台为椭圆碗） */
  const CROWD_SPOTS = [
    { x: 40,   y: 2,  z: -28 },    // 内场前区
    { x: 95,   y: 22, z: 0 },      // 主看台
    { x: -95,  y: 22, z: 0 },      // 后看台
    { x: 0,    y: 24, z: 128 },    // 左看台
    { x: 0,    y: 24, z: -128 },   // 右看台
  ];
  const STAGE = { x: 0, y: 23.7, z: 0 };   // LED box 中心（主扩声位置）

  /* ── 工具 ────────────────────────────────────────────────────────── */
  const track = (node, t) => { live.push({ node, t }); if (live.length > 800) live.splice(0, 200); return node; };
  const env = (g, t, a, peak, d, sus, r) => { g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(peak, t + a); g.gain.exponentialRampToValueAtTime(Math.max(0.0001, peak * sus), t + a + d); g.gain.exponentialRampToValueAtTime(0.0001, t + a + d + r); };
  const rnd = (a, b) => a + Math.random() * (b - a);
  const pick = (arr) => arr[Math.floor(Math.random() * arr.length)];

  /* ── 改进体育馆混响 IR（早反射 + 指数尾混响，比随机噪声更自然）────── */
  function makeIR() {
    const sr = ctx.sampleRate;
    const len = Math.floor(sr * 3.6);
    const ir = ctx.createBuffer(2, len, sr);
    // 早反射：约 10 个离散回声，模拟场馆墙面，间隔按体育场尺度（~200m 折返）
    const early = [[0.021, 0.62], [0.037, 0.5], [0.054, 0.42], [0.073, 0.36], [0.095, 0.3], [0.12, 0.26], [0.15, 0.22], [0.18, 0.18], [0.22, 0.15], [0.26, 0.12]];
    for (let c = 0; c < 2; c++) {
      const d = ir.getChannelData(c);
      for (let i = 0; i < len; i++) d[i] = 0;
      for (const [t, amp] of early) {
        const k = Math.floor(t * sr);
        if (k < len) d[k] += (Math.random() * 0.5 + 0.5) * amp;
      }
      // 尾混响：从 ~40ms 起指数衰减的染色噪声，低频衰减更慢（暖）
      let lp = 0;
      for (let i = Math.floor(0.04 * sr); i < len; i++) {
        const k = i / len;
        const w = Math.random() * 2 - 1;
        lp = lp * 0.55 + w * 0.45;                    // 一阶低通，去"沙沙"感
        d[i] += lp * Math.pow(1 - k, 2.4) * 0.55;
      }
      // 归一化，避免 clip
      let peak = 0; for (let i = 0; i < len; i++) peak = Math.max(peak, Math.abs(d[i]));
      if (peak > 0) { const s = 0.9 / peak; for (let i = 0; i < len; i++) d[i] *= s; }
    }
    return ir;
  }

  /* ── 素材加载 ────────────────────────────────────────────────────── */
  function loadAssets() {
    if (assetsStarted) return; assetsStarted = true;
    let pending = 0;
    for (const id in ASSETS) {
      ASSETS[id].forEach((url, i) => {
        pending++;
        fetch(url, { cache: 'force-cache' })
          .then((r) => { if (!r.ok) throw new Error(r.status); return r.arrayBuffer(); })
          .then((ab) => ctx.decodeAudioData(ab))
          .then((b) => { (bufs[id] = bufs[id] || [])[i] = b; })
          .catch(() => { assetError = true; })
          .finally(() => { if (--pending <= 0) { assetsReady = Object.keys(bufs).length > 0; if (assetsReady) swapCrowdToSamples(); } });
      });
    }
    if (pending === 0) assetsReady = false;
  }

  /* ── 播放一个采样（可定位到 panner，可选速率微调 + 增益包络）─────── */
  function playBuffer(id, opts) {
    opts = opts || {};
    const list = bufs[id];
    if (!list || !list.length) return null;
    const buf = pick(list.filter(Boolean));
    if (!buf) return null;
    const src = ctx.createBufferSource();
    src.buffer = buf;
    src.playbackRate.value = opts.rate || (1 + rnd(-0.04, 0.04));
    const g = ctx.createGain();
    const p = ctx.createPanner();
    p.panningModel = 'HRTF';
    p.distanceModel = 'inverse';
    p.refDistance = 6; p.maxDistance = 600; p.rolloffFactor = 1.2;
    const pos = opts.pos || STAGE;
    p.positionX.value = pos.x; p.positionY.value = pos.y; p.positionZ.value = pos.z;
    src.connect(g); g.connect(p);
    const out = opts.out || crowdBus;
    p.connect(out);
    if (opts.wet !== false) p.connect(wet);
    const t = ctx.currentTime + (opts.delay || 0);
    const peak = opts.gain == null ? 1 : opts.gain;
    const dur = buf.duration / (opts.rate || 1);
    g.gain.setValueAtTime(0.0001, t);
    g.gain.exponentialRampToValueAtTime(peak, t + (opts.attack || 0.08));
    if (opts.fade !== false) {
      g.gain.setValueAtTime(peak, t + dur - (opts.fadeOut || 0.4));
      g.gain.exponentialRampToValueAtTime(0.0001, t + dur + 0.05);
    }
    src.start(t, opts.offset || 0, opts.dur != null ? opts.dur : buf.duration);
    src.stop(t + dur + 0.1);
    track(src, t);
    return src;
  }

  /* ── 持续观众底噪（真实采样循环 + 多层错位，消除循环痕迹）────────── */
  const ambLayers = [];
  function startAmbience() {
    if (ambLayers.length) return;
    const spots = CROWD_SPOTS;
    // 2~3 层，每层错开起点、微调速、分到不同看台
    const n = Math.min(3, (bufs.ambience || []).filter(Boolean).length || 0);
    for (let i = 0; i < n; i++) {
      const buf = bufs.ambience[i % bufs.ambience.length];
      if (!buf) continue;
      const src = ctx.createBufferSource();
      src.buffer = buf; src.loop = true;
      src.playbackRate.value = 1 + (i - 1) * 0.03 + rnd(-0.015, 0.015);
      const g = ctx.createGain(); g.gain.value = 0.0001;
      const p = ctx.createPanner();
      p.panningModel = 'HRTF'; p.distanceModel = 'inverse';
      p.refDistance = 6; p.maxDistance = 600; p.rolloffFactor = 1.1;
      const spot = spots[i % spots.length];
      p.positionX.value = spot.x; p.positionY.value = spot.y; p.positionZ.value = spot.z;
      src.connect(g); g.connect(p); p.connect(crowdBus); p.connect(wet);
      src.start(0, rnd(0, buf.duration));
      ambLayers.push({ src, g, p });
    }
  }
  function setAmbienceGain(v, now) {
    const per = ambLayers.length ? 1 / ambLayers.length : 1;
    for (const l of ambLayers) l.g.gain.setTargetAtTime(Math.max(0.0001, v * per), now || ctx.currentTime, 0.4);
  }

  /* ── 程序化降级观众（素材未就绪时用白噪声人群，维持可听）────────── */
  let fallbackCrowd = null;
  function startFallbackCrowd() {
    if (fallbackCrowd) return;
    const src = ctx.createBufferSource(); src.buffer = noiseBuf; src.loop = true;
    const filt = ctx.createBiquadFilter(); filt.type = 'bandpass'; filt.frequency.value = 900; filt.Q.value = 0.5;
    const lp = ctx.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 2600;
    const g = ctx.createGain(); g.gain.value = 0;
    src.connect(filt); filt.connect(lp); lp.connect(g); g.connect(crowdBus); g.connect(wet);
    src.start();
    fallbackCrowd = { src, g, filt };
  }
  function swapCrowdToSamples() {
    // 用真实采样替换降级白噪声：淡出降级，淡入采样
    const now = ctx.currentTime;
    if (fallbackCrowd) { fallbackCrowd.g.gain.setTargetAtTime(0, now, 0.4); setTimeout(() => { try { fallbackCrowd.src.stop(); } catch (e) {} }, 1200); }
    startAmbience();
  }

  /* ── 初始化音频图 ────────────────────────────────────────────────── */
  function init() {
    if (ctx) return;
    const AC = window.AudioContext || window.webkitAudioContext;
    if (!AC) return;
    ctx = new AC();

    master = ctx.createGain(); master.gain.value = vol;
    comp = ctx.createDynamicsCompressor();
    comp.threshold.value = -14; comp.knee.value = 10; comp.ratio.value = 4; comp.attack.value = 0.004; comp.release.value = 0.22;
    master.connect(comp); comp.connect(ctx.destination);

    // 混响总线（改进 IR）
    conv = ctx.createConvolver(); conv.buffer = makeIR();
    wet = ctx.createGain(); wet.gain.value = 0.30;
    wet.connect(conv); conv.connect(master);

    // 音乐：总线 → EQ → 舞台 Panner
    musicBus = ctx.createGain(); musicBus.gain.value = 0.55;
    musicEQ = ctx.createBiquadFilter(); musicEQ.type = 'peaking'; musicEQ.frequency.value = 220; musicEQ.gain.value = 1.5; musicEQ.Q.value = 0.7; // 低频增强，避免单薄
    musicPanner = ctx.createPanner();
    musicPanner.panningModel = 'HRTF'; musicPanner.distanceModel = 'inverse';
    musicPanner.refDistance = 8; musicPanner.maxDistance = 900; musicPanner.rolloffFactor = 1.1;
    musicPanner.positionX.value = STAGE.x; musicPanner.positionY.value = STAGE.y; musicPanner.positionZ.value = STAGE.z;
    musicBus.connect(musicEQ); musicEQ.connect(musicPanner); musicPanner.connect(master); musicPanner.connect(wet);

    duck = ctx.createGain(); duck.gain.value = 1;
    // 音乐合成节点接到 musicBus（经由 duck 做 kick 闪避）
    duck.connect(musicBus);

    // 观众总线 + 特效总线
    crowdBus = ctx.createGain(); crowdBus.gain.value = 1; crowdBus.connect(master);
    sfx = ctx.createGain(); sfx.gain.value = 0.9; sfx.connect(master); sfx.connect(wet);

    noiseBuf = ctx.createBuffer(1, ctx.sampleRate * 2, ctx.sampleRate);
    const nd = noiseBuf.getChannelData(0); for (let i = 0; i < nd.length; i++) nd[i] = Math.random() * 2 - 1;

    startFallbackCrowd();          // 降级底噪先启动，采样就绪后切换
    loadAssets();                  // 异步加载真实采样
  }

  /* ── 音乐合成（保留 build 12 逻辑，输出改经 duck→musicBus→EQ→Panner）── */
  function osc(type, f, t, dur, out) { const o = ctx.createOscillator(); o.type = type; o.frequency.setValueAtTime(f, t); o.connect(out); o.start(t); o.stop(t + dur + 0.05); return track(o, t); }
  function noise(t, dur, out) { const s = ctx.createBufferSource(); s.buffer = noiseBuf; s.loop = true; s.connect(out); s.start(t, Math.random()); s.stop(t + dur + 0.05); return track(s, t); }

  function kick(t, g) {
    const o = ctx.createOscillator(); const e = ctx.createGain();
    o.frequency.setValueAtTime(150, t); o.frequency.exponentialRampToValueAtTime(42, t + 0.12);
    env(e, t, 0.002, 1.0 * g, 0.08, 0.5, 0.25);
    o.connect(e); e.connect(duck); o.start(t); o.stop(t + 0.45); track(o, t);
    duck.gain.setValueAtTime(0.4, t); duck.gain.linearRampToValueAtTime(1, t + 0.2);
  }
  function clap(t, g) {
    const f = ctx.createBiquadFilter(); f.type = 'bandpass'; f.frequency.value = 1500; f.Q.value = 0.8;
    const e = ctx.createGain(); env(e, t, 0.001, 0.5 * g, 0.03, 0.3, 0.18);
    f.connect(e); e.connect(duck); e.connect(wet); noise(t, 0.25, f);
  }
  function hat(t, g, open) {
    const f = ctx.createBiquadFilter(); f.type = 'highpass'; f.frequency.value = 7500;
    const e = ctx.createGain(); env(e, t, 0.001, 0.16 * g, 0.02, 0.2, open ? 0.15 : 0.04);
    f.connect(e); e.connect(duck); noise(t, 0.2, f);
  }
  function bass(t, midi, dur, g) {
    const f = ctx.createBiquadFilter(); f.type = 'lowpass'; f.frequency.setValueAtTime(900, t); f.frequency.exponentialRampToValueAtTime(180, t + dur); f.Q.value = 6;
    const e = ctx.createGain(); env(e, t, 0.005, 0.32 * g, 0.06, 0.6, dur * 0.6);
    f.connect(e); e.connect(duck);
    osc('sawtooth', mtof(midi - 24), t, dur, f); osc('sawtooth', mtof(midi - 24) * 1.006, t, dur, f);
    const s = ctx.createGain(); env(s, t, 0.005, 0.35 * g, 0.1, 0.8, dur * 0.7); s.connect(duck); osc('sine', mtof(midi - 24), t, dur, s);
  }
  function pad(t, chord, dur, open, g) {
    const f = ctx.createBiquadFilter(); f.type = 'lowpass'; f.frequency.setValueAtTime(400 + open * 3800, t); f.Q.value = 1.2;
    const e = ctx.createGain(); e.gain.setValueAtTime(0.0001, t); e.gain.linearRampToValueAtTime(0.07 * g, t + 0.25); e.gain.linearRampToValueAtTime(0.06 * g, t + dur - 0.1); e.gain.linearRampToValueAtTime(0.0001, t + dur + 0.4);
    f.connect(e); e.connect(duck); e.connect(wet);
    for (const m of chord) for (const d of [-0.11, 0, 0.12]) osc('sawtooth', mtof(m) * Math.pow(2, d / 12), t, dur + 0.4, f);
  }
  function lead(t, midi, dur, g) {
    const f = ctx.createBiquadFilter(); f.type = 'lowpass'; f.frequency.value = 3200; f.Q.value = 2;
    const e = ctx.createGain(); env(e, t, 0.01, 0.09 * g, 0.1, 0.6, dur);
    f.connect(e); e.connect(duck); e.connect(wet);
    osc('square', mtof(midi), t, dur + 0.2, f); osc('sawtooth', mtof(midi + 12) * 1.003, t, dur + 0.2, f);
  }
  function riser(t0, t1) {
    const f = ctx.createBiquadFilter(); f.type = 'bandpass'; f.Q.value = 3;
    f.frequency.setValueAtTime(300, t0); f.frequency.exponentialRampToValueAtTime(9000, t1);
    const e = ctx.createGain(); e.gain.setValueAtTime(0.0001, t0); e.gain.exponentialRampToValueAtTime(0.35, t1); e.gain.linearRampToValueAtTime(0.0001, t1 + 0.05);
    f.connect(e); e.connect(duck); e.connect(wet); noise(t0, t1 - t0, f);
  }
  function impact(t, g) {
    const o = ctx.createOscillator(); const e = ctx.createGain();
    o.frequency.setValueAtTime(90, t); o.frequency.exponentialRampToValueAtTime(28, t + 1.2);
    env(e, t, 0.003, 0.9 * g, 0.3, 0.4, 1.6);
    o.connect(e); e.connect(sfx); o.start(t); o.stop(t + 2.2); track(o, t);
    const f = ctx.createBiquadFilter(); f.type = 'lowpass'; f.frequency.value = 1800;
    const n = ctx.createGain(); env(n, t, 0.002, 0.5 * g, 0.2, 0.3, 1.0); f.connect(n); n.connect(sfx); noise(t, 1.5, f);
  }

  function schedule(fromShow, toShow) {
    const b0 = Math.ceil(fromShow / (BEAT / 4) - 1e-6), b1 = Math.floor(toShow / (BEAT / 4));
    for (let q = b0; q <= b1; q++) {
      const ts = q * BEAT / 4;
      if (ts < fromShow || ts >= toShow) continue;
      const at = anchorCtx + (ts - anchorShow) / speed;
      if (at < ctx.currentTime - 0.01) continue;
      const S = section(ts);
      const sixteenth = q % 4, beat = Math.floor(q / 4), inBar = beat % 4;
      const bar = Math.floor(ts / BAR);
      const g = S.quiet;
      if (sixteenth === 0) {
        if (S.four || (S.kick && inBar % 2 === 0)) kick(at, g * (S.four ? 1 : 0.8));
        else if (S.heart && (inBar === 0)) kick(at, 0.55);
        if (S.clap && (inBar === 1 || inBar === 3)) clap(at, g);
        if (inBar === 0 && S.pad) pad(at, CHORDS[bar % 4], BAR, S.padOpen, g);
      }
      if (S.heart && sixteenth === 3 && inBar === 0) kick(at, 0.4);
      if (S.hats && sixteenth === 2) hat(at, g, inBar === 3);
      if (S.hat16 && sixteenth % 2 === 1) hat(at, g * 0.6, false);
      if (S.bass && sixteenth === 2) bass(at, ROOTS[bar % 4], BEAT * 0.45, g);
      if (S.lead && sixteenth % 2 === 0) {
        const i = Math.floor(q / 2) % 16;
        if (i % 3 !== 2) lead(at, LEAD[(i + bar * 3) % 16], BEAT * 0.4, g);
      }
      for (const d of DROPS) if (Math.abs(ts - d) < 1e-3) impact(at, 1);
      for (const r of RISERS) if (Math.abs(ts - r[0]) < 1e-3) riser(at, anchorCtx + (r[1] - anchorShow) / speed);
      for (const d of DROPS) if (ts >= d - BAR && ts < d && S.clap !== undefined) { const k = (ts - (d - BAR)) / BAR; if (sixteenth % (k > 0.5 ? 1 : 2) === 0) clap(at, 0.35 + k * 0.6); }
    }
  }

  function flushFuture() {
    const now = ctx.currentTime;
    for (const l of live) if (l.t > now + 0.01) { try { l.node.stop(now); } catch (e) {} }
    live.length = 0;
    duck.gain.cancelScheduledValues(now); duck.gain.setValueAtTime(1, now);
  }

  /* ── 观众反应动态触发（真实采样；跟随演出状态）────────────────────── */
  function crowdTrigger(showT, energy, crowd, isPlaying, dt) {
    if (!isPlaying) return;
    const now = ctx.currentTime;
    // 欢呼：能量越高触发越频繁，音量越大；drop 时间点强制爆发
    const dropped = DROPS.some((d) => prevShow <= d && showT > d);
    const cheerGain = 0.5 + 0.5 * crowd + (dropped ? 0.35 : 0);
    if (showT >= nextCheer) {
      const hasSamples = (bufs.cheer || []).some(Boolean);
      const list = bufs.cheer && bufs.cheer.length ? bufs.cheer.filter(Boolean) : null;
      const interval = rnd(1.6, 4.5) / (0.5 + energy);
      nextCheer = showT + interval;
      if (hasSamples) {
        // 1~2 声重叠欢呼，随机分区、随机延迟、随机音量 → 自然人群层次
        const n = energy > 0.8 ? 2 : 1;
        for (let k = 0; k < n; k++) {
          playBuffer('cheer', {
            pos: pick(CROWD_SPOTS),
            delay: rnd(0, 0.4),
            gain: cheerGain * rnd(0.5, 1.0) * (k ? 0.7 : 1),
            rate: rnd(0.94, 1.06),
          });
        }
      } else if (dropped) {
        // 降级：合成 cheer（白噪声带通）
        const f = ctx.createBiquadFilter(); f.type = 'bandpass'; f.frequency.value = 1100; f.Q.value = 0.4;
        const e = ctx.createGain(); e.gain.setValueAtTime(0.0001, now); e.gain.exponentialRampToValueAtTime(0.5 * cheerGain, now + 0.6); e.gain.exponentialRampToValueAtTime(0.0001, now + 4);
        f.connect(e); e.connect(crowdBus); e.connect(wet); noise(0, 4.2, f);
      }
    }
    // 掌声：演出开始（t<3s）与结束（t>128s）区段更密集
    const clapZone = showT < 4 || showT > 128;
    if (showT >= nextApplause) {
      nextApplause = showT + (clapZone ? rnd(1.5, 3) : rnd(8, 16));
      const hasApp = (bufs.applause || []).some(Boolean);
      if (hasApp) {
        playBuffer('applause', {
          pos: pick(CROWD_SPOTS),
          delay: rnd(0, 0.3),
          gain: (clapZone ? rnd(0.6, 1) : rnd(0.25, 0.5)) * (0.5 + 0.5 * crowd),
          rate: rnd(0.96, 1.04),
        });
      }
    }
  }

  /* ── 对外接口 ────────────────────────────────────────────────────── */
  A.enable = function (on) {
    if (on) { init(); if (!ctx) return false; ctx.resume(); enabled = true; master.gain.setTargetAtTime(vol, ctx.currentTime, 0.2); A._resync = true; }
    else if (ctx) { enabled = false; master.gain.setTargetAtTime(0, ctx.currentTime, 0.1); flushFuture(); }
    return enabled;
  };
  A.isOn = () => enabled;
  A.setVolume = (v) => { vol = v; if (ctx && enabled) master.gain.setTargetAtTime(v, ctx.currentTime, 0.1); };
  A.assetsReady = () => assetsReady;
  A.preload = () => { init(); };

  // 每帧更新 listener：跟随相机位置与朝向（three.js 世界坐标，Y 向上）
  A.setListener = function (x, y, z, fx, fy, fz, ux, uy, uz) {
    if (!ctx) return;
    const L = ctx.listener;
    const now = ctx.currentTime;
    if (L.positionX) {
      L.positionX.setTargetAtTime(x, now, 0.05); L.positionY.setTargetAtTime(y, now, 0.05); L.positionZ.setTargetAtTime(z, now, 0.05);
      L.forwardX.setTargetAtTime(fx, now, 0.05); L.forwardY.setTargetAtTime(fy, now, 0.05); L.forwardZ.setTargetAtTime(fz, now, 0.05);
      L.upX.setTargetAtTime(ux, now, 0.05); L.upY.setTargetAtTime(uy, now, 0.05); L.upZ.setTargetAtTime(uz, now, 0.05);
    } else if (L.setPosition) {
      L.setPosition(x, y, z); L.setOrientation(fx, fy, fz, ux, uy, uz);
    }
  };

  // 每帧同步：音乐调度 + 观众动态（签名与 build 12 兼容）
  A.sync = function (showT, isPlaying, spd, energy, crowd) {
    if (!ctx || !enabled) return;
    const now = ctx.currentTime;
    const expect = anchorShow + (now - anchorCtx) * speed;
    if (A._resync || Math.abs(expect - showT) > 0.12 || spd !== speed || isPlaying !== playing) {
      flushFuture();
      anchorCtx = now + 0.05; anchorShow = showT; speed = spd; playing = isPlaying;
      schedUntil = showT; A._resync = false;
    }
    // 观众底噪：跟随 crowd 参数（采样 or 降级）
    const bedGain = (0.05 + 0.24 * crowd) * (isPlaying ? 1 : 0.6);
    if (ambLayers.length) setAmbienceGain(bedGain, now);
    else if (fallbackCrowd) fallbackCrowd.g.gain.setTargetAtTime(bedGain * 0.8, now, 0.3);
    // 动态观众反应
    if (isPlaying) crowdTrigger(showT, energy, crowd, isPlaying, 1 / 60);
    prevShow = showT;
    if (!isPlaying) return;
    const ahead = anchorShow + (now + 0.3 - anchorCtx) * speed;
    if (ahead > schedUntil) {
      if (ahead < showT) schedUntil = showT;
      schedule(schedUntil, ahead);
      schedUntil = ahead;
    }
  };

  /* ── 一次性特效（build 12 兼容；cheer/boom 用采样，其余保留合成）── */
  A.fx = function (type, inSec, dist, gain) {
    if (!ctx || !enabled) return;
    const t = ctx.currentTime + Math.max(0, inSec || 0) + (dist || 0) / 343;
    const g = (gain == null ? 1 : gain) / (1 + (dist || 0) / 160);
    if (type === 'boom') {
      const o = ctx.createOscillator(), e = ctx.createGain();
      o.frequency.setValueAtTime(70 + Math.random() * 30, t); o.frequency.exponentialRampToValueAtTime(30, t + 0.6);
      env(e, t, 0.002, 0.8 * g, 0.15, 0.35, 0.9); o.connect(e); e.connect(sfx); o.start(t); o.stop(t + 1.4); track(o, t);
      const f = ctx.createBiquadFilter(); f.type = 'lowpass'; f.frequency.value = 2400;
      const n = ctx.createGain(); env(n, t, 0.001, 0.7 * g, 0.08, 0.2, 0.7); f.connect(n); n.connect(sfx); noise(t, 1.0, f);
      for (let i = 0; i < 14; i++) { const tc = t + 0.9 + Math.random() * 1.4; const hf = ctx.createBiquadFilter(); hf.type = 'highpass'; hf.frequency.value = 3000; const ce = ctx.createGain(); env(ce, tc, 0.001, 0.12 * g, 0.01, 0.1, 0.03); hf.connect(ce); ce.connect(sfx); noise(tc, 0.06, hf); }
    } else if (type === 'whoosh') {
      const f = ctx.createBiquadFilter(); f.type = 'bandpass'; f.Q.value = 0.9; f.frequency.setValueAtTime(400, t); f.frequency.exponentialRampToValueAtTime(140, t + 1.1);
      const e = ctx.createGain(); env(e, t, 0.03, 0.9 * g, 0.4, 0.5, 0.6); f.connect(e); e.connect(sfx); noise(t, 1.4, f);
    } else if (type === 'hiss') {
      const f = ctx.createBiquadFilter(); f.type = 'highpass'; f.frequency.value = 2500;
      const e = ctx.createGain(); env(e, t, 0.01, 0.4 * g, 0.5, 0.4, 0.5); f.connect(e); e.connect(sfx); noise(t, 1.2, f);
    } else if (type === 'launch') {
      const f = ctx.createBiquadFilter(); f.type = 'bandpass'; f.Q.value = 4; f.frequency.setValueAtTime(800, t); f.frequency.exponentialRampToValueAtTime(3200, t + 1.6);
      const e = ctx.createGain(); env(e, t, 0.05, 0.08 * g, 0.6, 0.6, 0.8); f.connect(e); e.connect(sfx); noise(t, 1.8, f);
    } else if (type === 'cheer') {
      // 优先真实采样，否则合成降级
      if (bufs.cheer && bufs.cheer.some(Boolean)) {
        playBuffer('cheer', { pos: pick(CROWD_SPOTS), delay: Math.max(0, inSec || 0), gain: g * 0.9, rate: rnd(0.95, 1.05) });
      } else {
        const f = ctx.createBiquadFilter(); f.type = 'bandpass'; f.frequency.value = 1100; f.Q.value = 0.4;
        const e = ctx.createGain(); e.gain.setValueAtTime(0.0001, t); e.gain.exponentialRampToValueAtTime(0.5 * g, t + 0.6); e.gain.exponentialRampToValueAtTime(0.0001, t + 4);
        f.connect(e); e.connect(master); e.connect(wet); noise(t, 4.2, f);
      }
    }
  };
})();
