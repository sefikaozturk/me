// Compact Perde for Vibes. Each adjacent physical key advances one step in the selected map.
(() => {
  const root = document.getElementById('perde');
  const $ = selector => root.querySelector(selector);
  const middle = 440 * 2 ** (-9 / 12);
  const chromatic = n => middle * 2 ** (n / 12);
  const presets = new Map();
  function define(name, description, pitch, steps = 12) {
    presets.set(name, { name, description, pitch, steps });
  }
  function cycle(name, ratios, description, base = middle, wrap = false) {
    const size = ratios.length;
    define(name, description || size + ' keys per octave', n => {
      let f = base * ratios[(n % size + size) % size] * 2 ** Math.floor(n / size);
      if (wrap) {
        while (f < 8) f *= 2;
        while (f > 16000) f /= 2;
      }
      return f;
    }, size);
  }

  const divisions = [7,12,13,17,19,22,24,31,34,41,53,72,96,1200];
  for (const count of divisions) {
    define(count + '-tone equal', count + ' keys per octave · ' + +(1200 / count).toFixed(3) + ' cents per step',
      n => middle * 2 ** (n / count), count);
  }
  const scales = {
    Major: [0,2,4,5,7,9,11], 'Natural minor': [0,2,3,5,7,8,10], 'Harmonic minor': [0,2,3,5,7,8,11],
    Dorian: [0,2,3,5,7,9,10], Lydian: [0,2,4,6,7,9,11], Phrygian: [0,1,3,5,7,8,10],
    Mixolydian: [0,2,4,5,7,9,10], Locrian: [0,1,3,5,6,8,10],
    'Major pentatonic': [0,2,4,7,9], Blues: [0,3,5,6,7,10],
    'Whole tone': [0,2,4,6,8,10], Octatonic: [0,1,3,4,6,7,9,10], 'Black keys only': [1,3,6,8,10]
  };
  for (const [name, steps] of Object.entries(scales)) {
    cycle(name, steps.map(n => 2 ** (n / 12)), null, middle, name === 'Black keys only');
  }
  // Perde's illustrative 53-step maps.
  function makam(name, steps, base, note) {
    cycle(name, steps.map(n => 2 ** (n / 53)), '7 keys per octave · 53-step tuning on ' + note, base, name === 'Hicaz');
  }
  makam('Hicaz', [0,5,17,22,31,40,44], 220, 'A');
  makam('Uşşak', [0,7,13,22,31,35,44], 220, 'A');
  makam('Rast', [0,9,17,22,31,40,48], 196, 'G');
  cycle('Just intonation', [1,16/15,9/8,6/5,5/4,4/3,45/32,3/2,8/5,5/3,9/5,15/8], 'Five-limit ratios on C');
  cycle('Pythagorean', [1,256/243,9/8,32/27,81/64,4/3,729/512,3/2,128/81,27/16,16/9,243/128], 'A chain of pure fifths');
  define('Bohlen–Pierce', '13 keys to triple the frequency', n => middle * 3 ** (n/13), 13);
  for (const gap of [.1,1,5,10]) define(gap + ' Hz apart', 'Fixed steps of ' + gap + ' Hz', n => middle + n * gap);
  define('Double the gaps', 'Each step doubles the previous gap', n => middle + 2 ** n - 1);
  define('Mirror', 'Lower pitches to the right', n => chromatic(-n));
  define('Glass', 'Three voices per key · ±6 cents', n => [-.06,0,.06].map(d => chromatic(n+d)));
  define('Parallel fifths', 'Each note adds a pure fifth', n => [chromatic(n),chromatic(n)*1.5]);
  define('Ripple', 'Wave-shaped bends up to 80 cents', n => chromatic(n + .8 * Math.sin(n)));
  define('Harmonics', 'Overtones of 16.35 Hz', n => middle / 16 * (61+n));

  const favorites = ['12-tone equal','17-tone equal','19-tone equal','Dorian','Lydian','Hicaz'];
  const buttons = new Map();
  const more = $('.more');
  const other = $('#other-tunings');
  function row(parent, label, names) {
    let group = parent;
    if (parent === other) {
      const heading = document.createElement('h4');
      heading.textContent = label;
      group = document.createElement('div');
      group.className = 'tuning-row';
      group.setAttribute('role', 'group');
      group.setAttribute('aria-label', label);
      parent.append(heading, group);
    }
    for (const name of names) {
      if (buttons.has(name)) continue;
      const b = document.createElement('button');
      b.type = 'button';
      b.textContent = name.replace(' equal', '');
      b.onclick = () => {
        retune(name);
        if (!other.hidden) {
          more.click();
          if (parent === other) more.focus({preventScroll:true});
          root.scrollIntoView({block:'nearest'});
        }
      };
      buttons.set(name, b);
      group.append(b);
    }
  }
  row($('.tuning-row'), '', favorites);
  row(other, 'Scales and modes', Object.keys(scales));
  row(other, 'More makams', ['Uşşak','Rast']);
  row(other, 'Equal divisions of the octave', divisions.map(n => n + '-tone equal'));
  row(other, 'Ratios and experiments', presets.keys());
  more.onclick = () => {
    other.hidden = !other.hidden;
    more.setAttribute('aria-expanded', String(!other.hidden));
    more.textContent = other.hidden ? 'More tunings' : 'Fewer tunings';
  };

  const piano = $('.piano'), graph = $('.keybed svg'), readout = $('.frequency');
  const listen = $('.listen'), latch = $('.latch'), volume = $('input'), instrument = $('select');
  const down = $('.register button:first-child'), up = $('.register button:last-child');
  const names = ['C','C♯','D','D♯','E','F','F♯','G','G♯','A','A♯','B'];
  const letters = "AWSEDFTGYHUJKOLP;'";
  const keys = [], dots = [], voices = new Map(), held = new Map();
  let current, start = 60, context, output, sustained = false, latched = false, timer;
  const note = midi => names[midi % 12] + (Math.floor(midi/12)-1);
  const frequencies = midi => [current.pitch(midi-60)].flat().filter(f => f >= 8 && f <= 16000);
  const label = midi => note(midi) + ' → ' + (frequencies(midi).map(f => +f.toFixed(3)).join(' + ') || '—') + ' Hz';
  const positions = [];
  let whites = 0;
  for (let i = 0; i <= 24; i++) {
    const black = names[i%12].includes('♯');
    const key = document.createElement('button');
    key.type = 'button';
    key.className = black ? 'key black' : 'key';
    key.dataset.index = i;
    const width = black ? .64 : 1;
    const x = whites + (black ? 0 : .5);
    positions.push(x * 40);
    key.style.left = (x - width / 2) / 15 * 100 + '%';
    key.style.width = 'calc(' + width / 15 * 100 + '% - 1px)';
    if (!black) whites++;
    key.onclick = e => {
      if (e.detail === 0) tap(start+i);
    };
    keys.push(key);
    piano.append(key);
  }

  function draw() {
    const data = keys.map((_,i) => Math.log2(frequencies(start+i)[0]));
    const valid = data.filter(Number.isFinite);
    const low = Math.min(...valid), high = Math.max(...valid);
    graph.replaceChildren();
    function shape(tag, attrs) {
      const el = document.createElementNS(graph.namespaceURI, tag);
      for (const [k,v] of Object.entries(attrs)) el.setAttribute(k,v);
      graph.append(el);
      return el;
    }
    const points = [];
    data.forEach((p,i) => {
      shape('path',{d:'M'+positions[i]+' 0v88',stroke:'#fff4d6',opacity:i%12 ? .06 : .23});
      if (Number.isFinite(p)) points.push([i,positions[i],72-56*(p-low)/(high-low || 1)]);
    });
    shape('polyline',{points:points.map(([,x,y]) => x+','+y).join(' '),stroke:'#edb093','stroke-width':1.5,fill:'none'});
    dots.length = 0;
    for (const [i,cx,cy] of points) dots[i] = shape('circle',{cx,cy,r:3});
  }

  function retune(name, first = start) {
    silence();
    current = presets.get(name);
    start = first;
    for (const [title, b] of buttons) b.setAttribute('aria-pressed',String(title === name));
    $('h3').textContent = name;
    listen.title = current.steps > 24 ? 'Hear the first 25 keys' : 'Hear the scale';
    $('.description').textContent = current.description;
    $('.register span').textContent = note(start) + ' – ' + note(start+24);
    const available = pos => keys.some((_,i) => frequencies(pos+i).length);
    down.disabled = start <= 0 || !available(start-12);
    up.disabled = start >= 96 || !available(start+12);
    keys.forEach((key,i) => {
      const midi = start+i;
      const shortcut = document.createElement('b');
      shortcut.textContent = letters[i] || '';
      key.replaceChildren(shortcut,note(midi));
      key.classList.toggle('middle',midi === 60);
      key.disabled = !frequencies(midi).length;
      key.title = label(midi);
      key.setAttribute('aria-label',key.title + (letters[i] ? ', press ' + letters[i] : ''));
    });
    draw();
    prepareKeys();
    readout.textContent = label(start + keys.findIndex(k => !k.disabled));
    $('.manual').scrollLeft = 0;
  }
  down.onclick = () => retune(current.name, start-12);
  up.onclick = () => retune(current.name, start+12);

  // Recorded single keys from Alexander Holm's Salamander Grand Piano V2.
  // Only load the register in view. Keep playing locally if a file is still in flight.
  const samples = new Map(), loading = new Set();
  let decoder;
  function sampleKey(f) {
    return Math.max(21, Math.min(108, 3 * Math.round((69 + 12*Math.log2(f/440))/3)));
  }
  async function loadKey(midi) {
    if (samples.has(midi) || loading.has(midi)) return;
    loading.add(midi);
    try {
      const file = ['C','Ds','Fs','A'][midi%12/3] + (Math.floor(midi/12)-1) + '.mp3';
      const res = await fetch('/assets/perde/' + file);
      if (!res.ok) return;
      const data = await res.arrayBuffer();
      if (!decoder) decoder = context || new (window.OfflineAudioContext || window.webkitOfflineAudioContext)(2,1,44100);
      const buffer = await decoder.decodeAudioData(data);
      // Match attack levels across the keyboard without flattening each note's decay.
      const dataLeft = buffer.getChannelData(0);
      const count = Math.min(dataLeft.length, Math.floor(buffer.sampleRate*.25));
      let energy = 0;
      for (let i=0; i<count; i++) energy += dataLeft[i]**2;
      const gain = Math.min(3, .085 / Math.max(.001, Math.sqrt(energy/count)));
      samples.set(midi,{buffer,gain});
    } catch {
      // A failed download can be retried the next time the key is played.
    } finally {
      loading.delete(midi);
    }
  }
  let nearby = false;
  function prepareKeys() {
    if (!nearby || !root.open || instrument.selectedIndex !== 0) return;
    keys.forEach((_,i) => frequencies(start+i).forEach(f => loadKey(sampleKey(f))));
  }
  if ('IntersectionObserver' in window) {
    const observer = new IntersectionObserver(([entry]) => {
      nearby = entry.isIntersecting;
      prepareKeys();
    }, {rootMargin:'500px 0px'});
    observer.observe(root);
  } else {
    nearby = true;
  }

  // Start audio only in response to a player gesture.
  function enableSound() {
    try {
      if (!context) {
        context = new (window.AudioContext || window.webkitAudioContext)();
        output = context.createGain();
        output.gain.value = volume.value / 100;
        const limiter = context.createDynamicsCompressor();
        output.connect(limiter).connect(context.destination);
      }
      if (context.state !== 'running') context.resume().catch(audioError);
      return true;
    } catch { audioError(); return false; }
  }
  function audioError() {
    $('.perde-status').textContent = 'Sound is unavailable. Check your browser’s audio settings.';
  }
  volume.oninput = () => {
    if (output) output.gain.setTargetAtTime(volume.value/100, context.currentTime, .015);
  };
  // Keep the hammer attack clear, with a little room sound behind the piano.
  let pianoOutput;
  function createPianoOutput() {
    const tone = context.createBiquadFilter();
    tone.type = 'highshelf';
    tone.frequency.value = 2400;
    tone.gain.value = -3.5;
    tone.connect(output);
    const room = context.createConvolver(), wet = context.createGain();
    const rate = context.sampleRate;
    const impulse = context.createBuffer(2, Math.floor(rate * 1.6), rate);
    for (let ch = 0; ch < 2; ch++) {
      const channel = impulse.getChannelData(ch);
      for (let i = Math.floor(rate*.018); i < channel.length; i++) {
        channel[i] = (Math.random()*2-1) * Math.exp(-4.5*i/rate);
      }
    }
    room.buffer = impulse;
    wet.gain.value = .15;
    tone.connect(room).connect(wet).connect(output);
    return tone;
  }

  function sound(pitches) {
    const bus = context.createGain();
    const sources = [];
    const kind = instrument.selectedIndex;
    if (!kind && !pianoOutput) pianoOutput = createPianoOutput();
    bus.connect(kind ? output : pianoOutput);
    const time = context.currentTime;
    const scale = 1 / Math.sqrt(pitches.length);
    for (const f of pitches) {
      if (!kind) {
        const target = sampleKey(f);
        if (!samples.has(target)) loadKey(target);
        let midi = target;
        if (!samples.has(midi)) {
          // Borrow a neighboring note while its closer recording loads.
          for (const candidate of samples.keys()) {
            if (Math.abs(candidate-target) <= 6 &&
                (!samples.has(midi) || Math.abs(candidate-target) < Math.abs(midi-target))) midi = candidate;
          }
        }
        if (samples.has(midi)) {
          const source = context.createBufferSource(), level = context.createGain();
          const {buffer, gain} = samples.get(midi);
          source.buffer = buffer;
          source.playbackRate.value = f / chromatic(midi-60);
          level.gain.value = gain * scale;
          source.connect(level).connect(bus);
          source.start(time);
          sources.push(source);
          continue;
        }
      }
      // Soft keyboard fallback for an immediate first touch on slow connections.
      const partials = kind === 0 ? [[1,.82,1.4],[1.001,.27,.9],[2.001,.32,.64],[3.003,.13,.29],[4.009,.06,.13]]
        : kind === 1 ? [[1,.72,0]] : [[1,.8,0],[2,.15,0],[3,.35,0],[5,.14,0],[7,.07,0]];
      for (const [ratio, strength, decay] of partials) {
        if (f*ratio >= context.sampleRate/2) continue;
        const source = context.createOscillator(), envelope = context.createGain();
        source.frequency.value = f*ratio;
        source.connect(envelope).connect(bus);
        envelope.gain.setValueAtTime(0,time);
        envelope.gain.linearRampToValueAtTime(strength*.13*scale,time+(kind ? .025 : .009));
        if (decay) envelope.gain.setTargetAtTime(0,time+.012,decay);
        source.start(time);
        if (decay) source.stop(time+decay*7);
        sources.push(source);
      }
    }
    return () => {
      const release = Math.max(context.currentTime, time + (kind ? .015 : .065));
      bus.gain.setTargetAtTime(0, release, kind ? .025 : .115);
      for (const source of sources) source.stop(release+(kind ? .25 : .85));
    };
  }
  function light(midi,on) {
    const i = midi-start;
    keys[i]?.classList.toggle('on',on);
    dots[i]?.classList.toggle('on',on);
    dots[i]?.setAttribute('r',on ? 6 : 3);
  }
  function end(midi) {
    voices.get(midi)?.();
    voices.delete(midi);
    light(midi,false);
  }
  function press(id,midi) {
    if (held.get(id) === midi) return;
    release(id);
    const pitches = frequencies(midi);
    if (!pitches.length || !enableSound()) return;
    if (voices.has(midi)) {
      end(midi);
      if (latched) return;
    }
    held.set(id,midi);
    voices.set(midi,sound(pitches));
    light(midi,true);
    readout.textContent = label(midi);
  }
  function damp() {
    if (sustained || latched) return;
    const playing = new Set(held.values());
    for (const midi of voices.keys()) if (!playing.has(midi)) end(midi);
  }
  function release(id) { if (held.delete(id)) damp(); }
  function tap(midi) {
    const token = Symbol();
    press(token,midi);
    setTimeout(() => release(token),280);
  }
  function setLatch(on) {
    latched = on;
    latch.setAttribute('aria-pressed',String(on));
    latch.textContent = on ? 'Latch on' : 'Latch off';
    damp();
  }
  latch.onclick = () => setLatch(!latched);
  function silence() {
    clearTimeout(timer);
    timer = undefined;
    listen.textContent = 'Hear scale';
    listen.classList.remove('playing');
    held.clear();
    sustained = false;
    setLatch(false);
  }
  instrument.onchange = () => { silence(); prepareKeys(); };
  listen.onclick = () => {
    const wasPlaying = timer !== undefined;
    silence();
    if (wasPlaying || !enableSound()) return;
    const available = keys.map((k,i) => start+i).filter(m => frequencies(m).length);
    const count = Math.min(current.steps+1,available.length);
    const offset = available.findIndex((m,i) => (m-60)%current.steps === 0 && available.length-i >= count);
    const notes = available.slice(Math.max(0,offset), Math.max(0,offset)+count);
    listen.classList.add('playing');
    listen.textContent = 'Stop';
    let i = 0;
    const advance = () => {
      release('scale');
      if (i === notes.length) {
        timer = undefined;
        listen.classList.remove('playing');
        listen.textContent = 'Hear scale';
        return;
      }
      press('scale',notes[i++]);
      timer = setTimeout(advance, i === notes.length ? 520 : count > 13 ? 155 : 310);
    };
    advance();
  };

  const pointers = new Map();
  function move(e) {
    const target = document.elementFromPoint(e.clientX,e.clientY)?.closest('.key');
    const index = target && piano.contains(target) ? +target.dataset.index : -1;
    if (pointers.get(e.pointerId) === index) return;
    pointers.set(e.pointerId,index);
    if (index < 0) release(e.pointerId);
    else press(e.pointerId,start+index);
  }
  piano.onpointerdown = e => {
    if (e.button !== 0) return;
    e.preventDefault();
    piano.setPointerCapture(e.pointerId);
    move(e);
  };
  piano.onpointermove = e => { if (pointers.has(e.pointerId)) move(e); };
  piano.onpointerup = piano.onpointercancel = piano.onlostpointercapture = e => {
    pointers.delete(e.pointerId);
    release(e.pointerId);
  };
  function inView() {
    const rect = piano.getBoundingClientRect();
    return root.open && rect.bottom > 0 && rect.top < innerHeight;
  }
  window.addEventListener('keydown', e => {
    if (e.key === 'Escape') { silence(); return; }
    if (!inView() || e.altKey || e.metaKey || e.ctrlKey || e.target.matches('input,textarea,select,[contenteditable]')) return;
    if (e.code === 'Space') {
      if (e.target.closest('button,summary,a') && ![...held.keys()].some(id => typeof id === 'string' && id !== 'scale')) return;
      e.preventDefault();
      sustained = true;
      return;
    }
    const i = letters.indexOf(e.key.toUpperCase());
    if (i < 0 || e.repeat) return;
    if (root.contains(e.target) && e.target.matches('button')) e.target.blur();
    press(e.code,start+i);
  });
  window.addEventListener('keyup', e => {
    if (e.code === 'Space') { sustained = false; damp(); }
    release(e.code);
  });
  function reset() { pointers.clear(); silence(); }
  window.addEventListener('blur',reset);
  document.addEventListener('visibilitychange', () => { if (document.hidden) reset(); });
  root.addEventListener('toggle', () => { if (!root.open) reset(); else prepareKeys(); });
  retune('Lydian');
})();
