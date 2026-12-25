// Live Lean on the slides (linked from every deck by SlidesMain.lean). A block ```live of a deck (Slides/Live.lean) is rendered by Verso as usual
// and carries its source (data-src) and the deck's header (data-pre). This script puts the blocks
// together into one file (`import Mathlib`, header, blocks in order), sends it to the Lean server of
// the course (the bridge of Lean Sheets: POST <backend>/file), and shows Lean's answer in a panel on
// the right: the goals at the cursor and the messages of the block. A click into a block makes it an
// editor; after each pause in typing Lean checks the file again. Changes stay in this browser.
// The tactic state, the expected type and the hovers in the editor are Lean's own, as in VS Code:
// POST <backend>/info asks the REPL what its language server would show at a place of the file.
// Key I shows or hides the panel. `?live=0` switches all of it off, `?backend=URL` uses another bridge.
// Taken in large part from Lean Sheets (site/sheet.js).
'use strict'
;(() => {
  const q = new URLSearchParams(location.search)
  if (q.get('live') === '0') return
  const BACKEND = (q.get('backend') || 'https://lean.mathematik.uni-freiburg.de/leancourse/lean').replace(/\/$/, '')
  const T = {
    lean: 'Lean', checking: 'Lean is checking …', checked: 'checked', offline: 'Lean cannot be reached', busy: 'Lean is busy, trying again …',
    slow: s => `Lean is checking … ${s} s`, stopped: n => `Checking stopped at line ${n} (too long)`,
    none: 'No Lean code on this slide.', pick: 'Click into the code: the tactic state at the cursor appears here.',
    state: 'Tactic state', startState: 'Tactic state at the start of the proof', goals: n => n === 1 ? '1 goal' : `${n} goals`, noGoals: 'No goals',
    expected: 'Expected type',
    messages: n => `Messages (${n})`, all: n => `All messages on this slide (${n})`,
    ok: 'no errors', errors: n => n === 1 ? '1 error' : `${n} errors`, wait: 'Lean is checking …',
    original: 'Original', allOriginal: 'Reset all', hide: 'Hide (key I)',
  }
  const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;').replace(/'/g, '&#39;')
  const cps = s => Array.from(s).length
  const el = (tag, cls, html) => { const e = document.createElement(tag); if (cls) e.className = cls; if (html != null) e.innerHTML = html; return e }
  const store = { get: k => { try { return localStorage.getItem(k) } catch { return null } }, set: (k, v) => { try { v == null ? localStorage.removeItem(k) : localStorage.setItem(k, v) } catch {} } }
  const sid = (() => { let s = store.get('live:sid'); if (!s) { s = Math.random().toString(36).slice(2, 14); store.set('live:sid', s) } return s })()
  const hash = s => { let h = 5381; for (let i = 0; i < s.length; i++) h = (h * 33 + s.charCodeAt(i)) >>> 0; return h.toString(36) }

  let blocks = [], pre = '', state = { messages: [], goals: [], file: '' }, checkedText = null, active = null, panel, body, statusEl

  function start() {
    tip = el('div', 'live-tip'); tip.hidden = true; document.body.append(tip)
    document.addEventListener('mousemove', ev => { clearTimeout(hoverTimer); hoverTimer = setTimeout(() => hoverAt(ev), 150) })
    document.addEventListener('keydown', () => { tip.hidden = true }, true)
    blocks = [...document.querySelectorAll('.live[data-src]')].map((e, i) => {
      const src = e.dataset.src.replace(/\s+$/, ''), key = 'live:' + location.pathname + ':' + i + ':' + hash(src)
      const saved = store.get(key)
      return { el: e, src, key, value: saved != null ? saved : src, hidden: e.classList.contains('live-hidden'), slide: e.closest('section') }
    })
    if (!blocks.length) return
    // (Verso's own hovers (tippy) in a live block: once Lean has checked the deck, Lean's hover replaces
    // them, otherwise both show; VersoSlides suppresses them only in blocks with a panel. Before that,
    // or when Lean is unreachable, Verso's stay.)
    for (const type of ['mouseenter', 'focus']) document.addEventListener(type, ev => {
      const t = ev.target
      if (!t.closest || !blocks.some(b => b.el.contains(t)) || checkedText == null || assemble() !== checkedText) return
      ev.stopPropagation()
    }, true)
    pre = blocks[0].el.dataset.pre || ''
    buildPanel()
    for (const b of blocks) {
      if (b.hidden) continue
      b.el.addEventListener('mousedown', ev => { if (!b.ed) openEditor(b, ev) })
      if (b.value !== b.src) openEditor(b)
    }
    Reveal.on('slidechanged', onSlide)
    Reveal.addKeyBinding({ keyCode: 73, key: 'I', description: 'Lean panel' }, () => toggle())
    onSlide()
    check()
  }

  // ---------- the panel on the right; the slides shrink beside it ----------
  function buildPanel() {
    panel = el('aside', 'live-panel')
    panel.innerHTML = `<div class="live-drag" title="⇔"></div><div class="live-top"><b>${T.lean}</b><span class="live-status"></span>` +
      `<button type="button" class="live-reset-all">${T.allOriginal}</button><button type="button" class="live-hide" title="${T.hide}">×</button></div><div class="live-body"></div>`
    document.body.append(panel)
    body = panel.querySelector('.live-body'); statusEl = panel.querySelector('.live-status')
    panel.querySelector('.live-hide').onclick = () => toggle(false)
    panel.querySelector('.live-reset-all').onclick = () => { for (const b of blocks) if (b.value !== b.src) reset(b); schedule() }
    const w = parseFloat(store.get('live:w')); if (w) document.documentElement.style.setProperty('--live-w', w + 'vw')
    const drag = panel.querySelector('.live-drag')
    drag.addEventListener('pointerdown', ev => {
      ev.preventDefault(); drag.setPointerCapture(ev.pointerId); document.body.classList.add('live-dragging')
      const move = e => { const f = Math.min(70, Math.max(18, (innerWidth - e.clientX) / innerWidth * 100)); document.documentElement.style.setProperty('--live-w', f + 'vw'); store.set('live:w', String(f)); Reveal.layout() }
      const up = () => { drag.removeEventListener('pointermove', move); drag.removeEventListener('pointerup', up); document.body.classList.remove('live-dragging'); Reveal.layout() }
      drag.addEventListener('pointermove', move); drag.addEventListener('pointerup', up)
    })
    toggle(store.get('live:off') !== '1')
  }
  function toggle(on) {
    on = on === undefined ? !document.body.classList.contains('live-on') : on
    document.body.classList.toggle('live-on', on)
    panel.hidden = !on
    store.set('live:off', on ? null : '1')
    Reveal.layout()
  }
  function onSlide() {
    const s = Reveal.getCurrentSlide()
    const mine = blocks.filter(b => !b.hidden && b.slide === s)
    for (const b of mine) fitWidth(b)
    if (!mine.includes(active)) setActive(mine[0] || null)
    tip.hidden = true
  }
  function setActive(b) {
    if (active) active.el.classList.remove('live-active'), active.ed && active.ed.classList.remove('live-active')
    active = b
    if (b) b.el.classList.add('live-active'), b.ed && b.ed.classList.add('live-active')
    showInfo()
  }
  function status(s, busy) { statusEl.textContent = s; statusEl.classList.toggle('busy', !!busy) }

  // ---------- an editor in place of the rendered block ----------
  function openEditor(b, ev) {
    const cs = getComputedStyle(b.el)
    let at = null
    if (ev) {   // (the place clicked: the text before it in the rendered block, as line and column)
      let node, off
      if (document.caretPositionFromPoint) { const c = document.caretPositionFromPoint(ev.clientX, ev.clientY); if (c) { node = c.offsetNode; off = c.offset } }
      else if (document.caretRangeFromPoint) { const c = document.caretRangeFromPoint(ev.clientX, ev.clientY); if (c) { node = c.startContainer; off = c.startOffset } }
      if (node && b.el.contains(node)) {
        const r = document.createRange(); r.setStart(b.el, 0); r.setEnd(node, off)
        const before = r.toString().split('\n'), L = b.value.split('\n'), line = Math.min(before.length - 1, L.length - 1)
        at = L.slice(0, line).reduce((a, l) => a + l.length + 1, 0) + Math.min(before[before.length - 1].length, L[line].length)
      }
    }
    const ed = el('div', 'live-ed'), hl = el('pre', 'live-layer'), marks = el('pre', 'live-layer live-marks'), ta = el('textarea')
    ta.spellcheck = false; ta.wrap = 'off'; ta.value = b.value
    ta.setAttribute('autocapitalize', 'off'); ta.setAttribute('autocomplete', 'off')
    for (const x of [ed, hl, marks, ta]) { x.style.fontFamily = cs.fontFamily; x.style.fontSize = cs.fontSize; x.style.lineHeight = cs.lineHeight }
    ed.append(hl, marks, ta)
    b.el.after(ed); b.el.style.display = 'none'
    Object.assign(b, { ed, hl, marks, ta, fs: parseFloat(cs.fontSize), lh: parseFloat(cs.lineHeight) || 1.45 * parseFloat(cs.fontSize) })
    fitWidth(b)
    ta.addEventListener('input', () => { b.value = ta.value; store.set(b.key, b.value === b.src ? null : b.value); draw(b); schedule() })
    ta.addEventListener('keydown', abbrev)
    ta.addEventListener('keydown', e => {
      // (not on to reveal.js: after the blur it would take Escape for the overview, PageDown for a second step)
      if (e.key === 'Escape') { ta.blur(); e.preventDefault(); e.stopPropagation() }
      if (e.key === 'PageDown' || e.key === 'PageUp') { ta.blur(); e.key === 'PageDown' ? Reveal.next() : Reveal.prev(); e.preventDefault(); e.stopPropagation() }
    })
    ta.addEventListener('scroll', () => { hl.scrollLeft = marks.scrollLeft = ta.scrollLeft })
    for (const e of ['focus', 'click', 'keyup', 'select']) ta.addEventListener(e, () => { if (active !== b) setActive(b); else showInfo() })
    draw(b)
    if (ev) { ev.preventDefault(); ta.focus(); if (at != null) ta.setSelectionRange(at, at); setActive(b) }
  }
  // The editor takes the width of the rendered block. On a slide that is not shown (an edit restored
  // when the deck loads) the block has no width yet: then this waits until the slide is shown.
  function fitWidth(b) {
    if (!b.ed || parseFloat(b.ed.style.width) > 0) return
    b.el.style.display = ''
    const w = b.el.offsetWidth
    b.el.style.display = 'none'
    if (w > 0) { b.ed.style.width = w + 'px'; draw(b) }
  }
  function reset(b) {
    b.value = b.src; store.set(b.key, null)
    if (b.ed) { b.ed.remove(); b.el.style.display = ''; b.ed = null }
  }
  // A line wider than the box: the editor's font gets smaller until it fits (down to 60 %), instead of
  // the end of the line going out of sight (a slide does not scroll, and Chrome hides the scroll bar).
  function fitFont(b) {
    if (!b.ed.clientWidth || !b.fs) return
    // (measured on the highlighted layer at the full size: it is set exactly as what one sees, and
    // its padding is in em, so everything scales by the same factor)
    const set = f => { for (const x of [b.hl, b.marks, b.ta]) { x.style.fontSize = b.fs * f + 'px'; x.style.lineHeight = b.lh * f + 'px' } }
    set(1)
    const need = b.hl.scrollWidth, have = b.hl.clientWidth
    if (need > have) set(Math.max(0.6, (have - 2) / need))
  }
  function draw(b) {
    const ta = b.ta
    b.hl.innerHTML = highlight(ta.value) + '\n'
    fitFont(b)
    const cs = getComputedStyle(ta), n = Math.max(1, ta.value.split('\n').length)
    ta.style.height = (n * parseFloat(cs.lineHeight) + parseFloat(cs.paddingTop) + parseFloat(cs.paddingBottom) + (ta.scrollWidth > ta.clientWidth ? 14 : 0)) + 'px'
    if (assemble() !== checkedText) { b.marks.innerHTML = ''; return }
    const text = ta.value, cls = new Uint8Array(text.length + 1)
    for (const m of state.messages) {
      const c = m.severity === 'error' ? 2 : m.severity === 'warning' ? 1 : 0
      if (!c || m.endLine < b.aStart || m.line > b.aEnd) continue
      let a = index(b, m.line, m.col), z = index(b, m.endLine, m.endCol)
      if (z <= a) { z = a; while (z < text.length && /\S/.test(text[z])) z++; if (z === a) z = Math.min(text.length, a + 1) }
      for (let i = a; i < z; i++) cls[i] = Math.max(cls[i], c)
    }
    let out = '', i = 0
    while (i < text.length) { let j = i; while (j < text.length && cls[j] === cls[i]) j++; const s = esc(text.slice(i, j)); out += cls[i] ? `<span class="${cls[i] === 2 ? 'e' : 'w'}">${s}</span>` : s; i = j }
    b.marks.innerHTML = out + '\n'
  }
  // a place of the file → an index in the text of a block
  function index(b, line, col) {
    const text = b.value, L = text.split('\n'), i = line - b.aStart
    if (i < 0) return 0
    if (i >= L.length) return text.length
    let p = L.slice(0, i).reduce((a, l) => a + l.length + 1, 0)
    col -= shift(b, i)
    for (let k = 0; k < col && p < text.length && text[p] !== '\n'; k++) p += text.codePointAt(p) > 0xffff ? 2 : 1
    return p
  }

  const shift = (b, i) => b.shift && b.shift.has(i) ? 2 : 0

  // ---------- the file: Mathlib, the header of the deck, the blocks in order ----------
  function assemble() {
    let out = '', line = 1
    const put = s => { out += s; line += s.split('\n').length - 1 }
    put('import Mathlib\n' + (pre ? pre + '\n' : '') + '\n')
    for (const b of blocks) {
      // (the bridge cuts the file where a line begins with a command; after `variable (n : ℕ) in` the
      // command goes on in the next line, which therefore gets two spaces: same for Lean, and no cut)
      const L = (b.value.replace(/\s+$/, '') || 'section end').split('\n')
      b.shift = new Set()
      for (let i = 1; i < L.length; i++) if (/\bin\s*$/.test(L[i - 1].replace(/--.*$/, '')) && /^\S/.test(L[i])) { L[i] = '  ' + L[i]; b.shift.add(i) }
      b.aStart = line; put(L.join('\n') + '\n'); b.aEnd = line - 1; put('\n')
    }
    return out
  }

  // ---------- Lean ----------
  let timer = null, seq = 0, ticker = null
  function schedule() { clearTimeout(timer); timer = setTimeout(check, 450); status(T.checking, true); showInfo() }
  const SEV = ['error', 'warning', 'info', 'information']
  function clean(j) {
    const num = x => Number.isFinite(Number(x)) ? Number(x) : 0, list = x => Array.isArray(x) ? x : []
    const str = x => typeof x === 'string' ? x : x == null ? '' : String(x)
    const pos = o => ({ line: num(o.line), col: num(o.col), endLine: num(o.endLine), endCol: num(o.endCol) })
    const objs = x => list(x).filter(o => o && typeof o === 'object')
    return {
      messages: objs(j.messages).map(m => ({ ...pos(m), severity: SEV.includes(m.severity) ? m.severity : 'error', text: str(m.text) })),
      goals: objs(j.goals).map(g => ({ ...pos(g), before: list(g.before).map(str), after: list(g.after).map(str), tactic: str(g.tactic) })),
      file: str(j.file),
    }
  }
  async function check(tries = 0) {
    const text = assemble(), my = ++seq, t0 = Date.now()
    status(T.checking, true)
    clearInterval(ticker)
    ticker = setInterval(() => { const s = Math.round((Date.now() - t0) / 1000); if (my === seq && s >= 3) status(T.slow(s), true); if (my !== seq) clearInterval(ticker) }, 1000)
    try {
      // (text/plain: a "simple" request, without the browser's preflight; the bridge reads JSON anyway)
      const r = await fetch(BACKEND + '/file', { method: 'POST', headers: { 'Content-Type': 'text/plain' }, body: JSON.stringify({ code: text, sid }) })
      const j = await r.json()
      if (my !== seq) return
      clearInterval(ticker)
      if (j.error) {
        if (j.error.kind === 'busy' || j.error.kind === 'timeout') { status(T.busy, true); if (tries < 10) setTimeout(() => my === seq && check(tries + 1), 2000); return }
        status(j.error.message || T.offline); return
      }
      state = clean(j); checkedText = text
      status(j.stopped ? T.stopped(j.stopped) : T.checked)
      for (const b of blocks) if (b.ed) draw(b)
      for (const b of blocks) {
        const mine = state.messages.filter(m => m.line >= b.aStart && m.line <= b.aEnd)
        b.el.classList.toggle('live-bad', mine.some(m => m.severity === 'error'))
        if (b.ed) b.ed.classList.toggle('live-bad', mine.some(m => m.severity === 'error'))
      }
      showInfo()
    } catch {
      if (my !== seq) return
      clearInterval(ticker); status(T.offline)
      if (tries < 5) setTimeout(() => my === seq && check(tries + 1), 3000)
    }
  }

  // ---------- the panel's content: the active block ----------
  function showInfo() {
    if (!body) return
    const b = active, slide = Reveal.getCurrentSlide(), here = blocks.filter(x => !x.hidden && x.slide === slide)
    if (!b) { body.innerHTML = `<p class="live-hint">${here.length ? T.pick : T.none}</p>`; return }
    const reset = b.value !== b.src ? `<button type="button" class="live-reset">${T.original}</button>` : ''
    if (assemble() !== checkedText) {   // (typing: the last answer, greyed, until Lean has the text)
      body.innerHTML = `<div class="live-head"><span class="live-badge wait">${T.wait}</span>${reset}</div>` + (body.dataset.b === b.key ? body.dataset.last || '' : '')
      for (const e of body.querySelectorAll('.live-part')) e.classList.add('stale')
      wire(b); return
    }
    const mine = state.messages.filter(m => m.line >= b.aStart && m.line <= b.aEnd), errs = mine.filter(m => m.severity === 'error').length
    const badge = errs ? `<span class="live-badge bad">${T.errors(errs)}</span>` : `<span class="live-badge ok">${T.ok}</span>`
    // the tactic state and the expected type: at the cursor in the editor, as Lean's language server
    // has them (/info; until the answer is there, the last one), else at the start of the block's first proof
    const focus = b.ta && document.activeElement === b.ta
    let gs = null, termGoal = null, line = null, shown = null
    // (Lean's answer at a place: the goals also with their subterms marked, for hovers in the panel)
    const ask = p => {
      const at = info(p)
      if (at.then) { at.then(() => { if (active === b) showInfo() }); return b.lastInfo || null }
      return (b.lastInfo = { ...at, at: p, file: state.file })
    }
    if (focus) {
      const before = b.ta.value.slice(0, b.ta.selectionStart), ls = before.lastIndexOf('\n') + 1
      const i = before.split('\n').length - 1
      line = b.aStart + i
      shown = ask({ line, col: cps(before.slice(ls)) + shift(b, i) }) || {}
      gs = shown.goals; termGoal = shown.termGoal
    } else {
      const first = state.goals.filter(g => g.line >= b.aStart && g.line <= b.aEnd).sort((x, y) => x.line - y.line || x.col - y.col)[0]
      gs = first ? first.before : null
      if (first) { const at = info({ line: first.line, col: first.col }); if (at.then) at.then(() => { if (active === b && !(b.ta && document.activeElement === b.ta)) showInfo() }); else if (at.goalsTagged) shown = { ...at, at: { line: first.line, col: first.col }, file: state.file } }
    }
    const tg = shown && shown.goalsTagged && shown.goalsTagged.length === (gs || []).length ? shown.goalsTagged : null
    const where = shown && shown.at ? ` data-file="${esc(shown.file)}" data-line="${shown.at.line}" data-col="${shown.at.col}"` : ''
    const sec = (title, html, open = true) => `<details class="live-sec"${open ? ' open' : ''}><summary>${title}</summary>${html}</details>`
    let html = ''
    if (gs) html += sec(focus ? T.state : T.startState, gs.length ? `<div class="live-count">${T.goals(gs.length)}</div>` + gs.map((g, k) => `<pre class="live-goal"${tg ? where : ''}>${tg ? taggedGoalHtml(tg[k]) : goalHtml(g)}</pre>`).join('') : `<div class="live-none">${T.noGoals}</div>`)
    else if (!focus) html += `<p class="live-hint">${T.pick}</p>`
    if (termGoal) html += sec(T.expected, shown.termGoalTagged ? `<pre class="live-goal"${where}>${taggedGoalHtml(shown.termGoalTagged)}</pre>` : `<pre class="live-goal">${goalHtml(termGoal.text)}</pre>`)
    if (focus) { const at = mine.filter(m => m.line <= line && line <= m.endLine); html += sec(T.messages(at.length), at.map(msgHtml).join('')) }
    const all = here.flatMap(x => state.messages.filter(m => m.line >= x.aStart && m.line <= x.aEnd))
    html += sec(T.all(all.length), all.map(msgHtml).join(''))
    const last = `<div class="live-part">${html}</div>`
    body.dataset.b = b.key; body.dataset.last = last
    body.innerHTML = `<div class="live-head">${badge}${reset}</div>` + last
    wire(b)
  }
  // a goal: the hypotheses, and the goal after ⊢ in bold, as in VS Code
  const goalHtml = g => esc(g).replace(/(^|\n)(⊢)/, '$1<b class="live-turnstile">$2</b>')
  // the same from Lean's goal with its subterms marked (`goalsTagged` of /info): each subterm a span
  // with its number, for its hover (`popup` of /info), as in VS Code
  const tagged = t => typeof t === 'string' ? esc(t) : Array.isArray(t) ? t.map(tagged).join('')
    : t && typeof t === 'object' ? `<span class="live-sub" data-i="${+t.i}">${tagged(t.c)}</span>` : ''
  const taggedGoalHtml = g => (g.user ? `case ${esc(g.user)}\n` : '') +
    (g.hyps || []).map(h => `${esc((h.names || []).join(' '))} : ${tagged(h.type)}${h.val ? ' := ' + tagged(h.val) : ''}\n`).join('') +
    `<b class="live-turnstile">${esc((g.prefix || '⊢ ').trim())}</b> ${tagged(g.type)}`
  // a message: its severity and the place in the code (the line, the part it is about underlined),
  // instead of a line number the slide does not show; a click goes there
  function msgHtml(m) {
    const b = blocks.find(x => m.line >= x.aStart && m.line <= x.aEnd), i = blocks.indexOf(b)
    const L = Array.from((b.value.split('\n')[m.line - b.aStart] || '')), sh = shift(b, m.line - b.aStart)
    let a = Math.max(0, m.col - sh), z = m.endLine === m.line ? Math.max(a + 1, m.endCol - sh) : L.length
    if (a >= L.length) { a = Math.max(0, L.length - 1); z = L.length }
    const lead = L.slice(0, a).join('').replace(/^\s+/, ''), cut = lead.length > 40 ? '…' + lead.slice(-38) : lead
    const where = esc(cut) + `<u>${esc(L.slice(a, z).join('') || ' ')}</u>` + esc(L.slice(z).join('').slice(0, 40))
    const sev = m.severity === 'information' ? 'info' : m.severity
    return `<div class="live-msg ${sev}" data-b="${i}" data-line="${m.line}" data-col="${m.col}"><div class="live-where"><span class="live-sev">${sev}</span><code>${where}</code></div><pre>${esc(m.text)}</pre></div>`
  }
  function wire(b) {
    const r = body.querySelector('.live-reset'); if (r) r.onclick = () => { reset(b); schedule() }
    for (const e of body.querySelectorAll('.live-where')) e.onclick = () => { const d = e.parentNode.dataset; jump(blocks[+d.b], +d.line, +d.col) }
  }
  // to a place of the file: the block's editor, the cursor there
  function jump(b, line, col) {
    if (!b) return
    if (b.slide !== Reveal.getCurrentSlide()) Reveal.slide(...Object.values(Reveal.getIndices(b.slide)).slice(0, 2))
    if (!b.ed) openEditor(b)
    const at = index(b, line, col)
    b.ta.focus(); b.ta.setSelectionRange(at, at); setActive(b)
  }
  // what Lean's language server shows at a place of the checked file (hover, tactic state, expected
  // type): the answer if it is known, else a promise of it
  const infos = new Map()
  function info(p) {
    const key = state.file + ':' + p.line + ':' + p.col
    const known = infos.get(key)
    if (known && !known.then) return known
    if (known) return known
    if (infos.size > 2000) infos.clear()
    const ask = fetch(BACKEND + '/info', { method: 'POST', headers: { 'Content-Type': 'text/plain' }, body: JSON.stringify({ sid, file: state.file, line: p.line, col: p.col }) })
      .then(r => r.json()).then(j => j && !j.error ? j : {}).catch(() => ({}))
      .then(j => { infos.set(key, j); return j })
    infos.set(key, ask)
    return ask
  }
  // what VS Code shows on hovering over a subterm of a goal in the panel (the term, its type, its
  // docstring): the subterm `i` of Lean's goals at a place
  const popups = new Map()
  function popup(file, line, col, i) {
    const key = [file, line, col, i].join(':')
    if (!popups.has(key)) {
      if (popups.size > 2000) popups.clear()
      popups.set(key, fetch(BACKEND + '/info', { method: 'POST', headers: { 'Content-Type': 'text/plain' }, body: JSON.stringify({ sid, file, line, col, popup: i }) })
        .then(r => r.json()).then(j => (j && j.popup) || null).catch(() => null))
    }
    return popups.get(key)
  }

  // ---------- hovering: in the code Lean's hover (/info), in the editor and in the rendered block; in the text Verso's ----------
  let tip = null   // (made in start(): this script runs in the head, before there is a body)
  let hoverTimer = null, hoverSeq = 0
  const canvas = document.createElement('canvas').getContext('2d')
  function placeAt(ev) {
    const t = ev.target, b = blocks.find(x => x.ta === t)
    if (!b) return placeInBlock(ev)
    if (b.aStart == null) return null
    const cs = getComputedStyle(t), r = t.getBoundingClientRect(), scale = r.width / t.offsetWidth || 1   // (reveal.js scales the slide)
    const i = Math.floor(((ev.clientY - r.top) / scale - parseFloat(cs.paddingTop)) / parseFloat(cs.lineHeight))
    const text = t.value.split('\n')[i]
    if (text === undefined) return null
    canvas.font = `${cs.fontSize} ${cs.fontFamily}`
    const x = (ev.clientX - r.left) / scale - parseFloat(cs.paddingLeft) + t.scrollLeft
    let w = 0, col = 0
    for (const ch of text) { const cw = canvas.measureText(ch).width; if (w + cw > x) return { line: b.aStart + i, col: col + shift(b, i) }; w += cw; col++ }
    return null
  }
  // the same in the rendered block, before a click made it an editor: the character under the mouse,
  // counted in the code's text (not in the output Verso shows inside the block)
  function placeInBlock(ev) {
    const b = blocks.find(x => !x.ed && !x.hidden && x.el.contains(ev.target))
    if (!b || b.aStart == null || b.value !== b.src) return null
    let node = null, off = 0
    if (document.caretPositionFromPoint) { const c = document.caretPositionFromPoint(ev.clientX, ev.clientY); if (c) { node = c.offsetNode; off = c.offset } }
    else if (document.caretRangeFromPoint) { const c = document.caretRangeFromPoint(ev.clientX, ev.clientY); if (c) { node = c.startContainer; off = c.startOffset } }
    if (!node || node.nodeType !== 3 || !b.el.contains(node) || node.parentElement.closest('.hover-info, .command-output, .tactic-state')) return null
    // (the caret falls between two characters: take the one whose box holds the mouse)
    const hit = i => { if (i < 0 || i >= node.length) return false; const r = document.createRange(); r.setStart(node, i); r.setEnd(node, i + 1); return [...r.getClientRects()].some(q => ev.clientX >= q.left && ev.clientX <= q.right && ev.clientY >= q.top && ev.clientY <= q.bottom) }
    if (hit(off)) {} else if (hit(off - 1)) off-- ; else return null
    const walk = document.createTreeWalker(b.el, NodeFilter.SHOW_TEXT, { acceptNode: n => n.parentElement.closest('.hover-info, .command-output, .tactic-state') ? NodeFilter.FILTER_REJECT : NodeFilter.FILTER_ACCEPT })
    let before = ''
    for (let n = walk.nextNode(); n; n = walk.nextNode()) {
      if (n === node) { before += n.data.slice(0, off); break }
      before += n.data
    }
    const lines = before.split('\n'), i = lines.length - 1
    if (i >= b.value.split('\n').length) return null
    return { line: b.aStart + i, col: [...lines[i]].length + shift(b, i) }
  }
  let marked = null   // (the subterm of a goal under the mouse)
  function mark(e) { if (marked && marked !== e) marked.classList.remove('live-hl'); marked = e; if (e) e.classList.add('live-hl') }
  async function hoverAt(ev) {
    const my = ++hoverSeq
    if (tip.contains(ev.target)) return
    // (a subterm of a goal in the panel: its hover, as in VS Code's infoview)
    const sub = ev.target.closest && ev.target.closest('.live-goal[data-line] .live-sub')
    mark(sub && !sub.closest('.stale') ? sub : null)
    if (marked) {
      const d = sub.closest('.live-goal').dataset
      const p = await popup(d.file, +d.line, +d.col, +sub.dataset.i)
      if (my !== hoverSeq) return
      if (!p) { tip.hidden = true; return }
      const head = p.expr || p.type ? `<div class="tdoc"><pre class="sig">${esc(p.expr || '')}${p.type ? (p.expr ? ' : ' : '') + esc(p.type) : ''}</pre></div>` : ''
      showTip(head + (p.doc ? mdHtml(p.doc) : ''), ev, panel.getBoundingClientRect().left)
      return
    }
    // (Lean in the text, `{name}` and `{lean}`: VersoSlides shows its info on a click; here also on hover,
    // from the same file the build wrote)
    const v = ev.target.closest && ev.target.closest('code.hl.lean.inline [data-verso-hover]')
    if (v) {
      const html = (await versoDocs())[v.dataset.versoHover]
      if (my === hoverSeq) html ? showTip(html, ev) : tip.hidden = true
      return
    }
    if (!blocks.length || assemble() !== checkedText) { tip.hidden = true; return }
    const p = placeAt(ev)
    if (!p) { tip.hidden = true; return }
    // (Lean's own hover at the place, as in VS Code)
    const h = (await info(p)).hover
    if (my !== hoverSeq) return
    if (!h || !h.text) { tip.hidden = true; return }
    showTip(mdHtml(h.text), ev)
  }

  let docs = null
  const versoDocs = () => docs || (docs = fetch('-verso-docs.json').then(r => r.ok ? r.json() : {}).catch(() => ({})))
  function showTip(html, ev, leftOf) {
    tip.innerHTML = html; tip.hidden = false
    // (a subterm in the panel: left of the panel, level with the mouse, so that it covers no goal)
    if (leftOf != null) {
      tip.style.maxHeight = innerHeight * 0.6 + 'px'
      const r = tip.getBoundingClientRect()
      tip.style.left = Math.max(8, leftOf - r.width - 10) + 'px'
      tip.style.top = Math.max(8, Math.min(ev.clientY - 16, innerHeight - r.height - 8)) + 'px'
      return
    }
    // (below the mouse or above it, where there is more room, and never over the line under the mouse:
    // a long docstring scrolls inside the tip instead)
    const below = innerHeight - ev.clientY - 26, above = ev.clientY - 20
    tip.style.maxHeight = Math.max(80, Math.min(innerHeight * 0.6, Math.max(below, above))) + 'px'
    const r = tip.getBoundingClientRect()
    const top = r.height <= below || below >= above ? ev.clientY + 18 : ev.clientY - 12 - r.height
    tip.style.left = Math.max(8, Math.min(ev.clientX + 12, innerWidth - r.width - 8)) + 'px'; tip.style.top = Math.max(8, top) + 'px'
  }
  // (Lean's hover, Markdown: code blocks, paragraphs, lists, `code`, *emphasis*, sections split by ***)
  const inline = t => esc(t).replace(/`([^`]+)`/g, '<code>$1</code>').replace(/\*\*([^*]+)\*\*/g, '<b>$1</b>').replace(/(^|[^\w*])\*([^*\n]+)\*(?!\w)/g, '$1<i>$2</i>')
  const mdHtml = text => text.trim().split(/\n\*\*\*\n/).map(part => '<div class="tdoc">' + part.split(/(?:^|\n)```[^\n]*\n([\s\S]*?)\n```/).map((p, i) =>
    i % 2 ? `<pre class="sig">${esc(p)}</pre>` : p.split(/\n\s*\n/).filter(x => x.trim()).map(x => /^\s*[*-] /.test(x)
      ? '<ul>' + x.split(/\n\s*[*-] /).map(li => `<li>${inline(li.replace(/^\s*[*-] /, ''))}</li>`).join('') + '</ul>'
      : '<p>' + inline(x) + '</p>').join('')).join('') + '</div>').join('')

  // ---------- Lean colours (the editor; the rendered block has Verso's) ----------
  const KW = new Set(('example theorem lemma def instance structure class inductive abbrev noncomputable variable open scoped ' +
    'namespace section end where by fun have show from at with calc match if then else let in do return obtain intro intros ' +
    'exact apply rw rwa simp simp_all omega ring linarith nlinarith norm_num decide constructor cases rcases induction use refine ' +
    'exists exfalso contradiction push_cast norm_cast exact_mod_cast zify lift positivity field_simp gcongr unfold specialize ' +
    'left right rfl trivial aesop tauto exact? apply? rw? using set_option universe attribute deriving').split(' '))
  function highlight(text) {
    let out = '', i = 0, depth = 0
    const n = text.length
    while (i < n) {
      if (depth > 0 || text.startsWith('/-', i)) {
        let j = i
        if (depth === 0) { depth = 1; j = i + 2 }
        while (j < n && depth > 0) { if (text.startsWith('/-', j)) { depth++; j += 2 } else if (text.startsWith('-/', j)) { depth--; j += 2 } else j++ }
        out += `<span class="cm">${esc(text.slice(i, j))}</span>`; i = j; continue
      }
      if (text.startsWith('--', i)) { let j = text.indexOf('\n', i); if (j < 0) j = n; out += `<span class="cm">${esc(text.slice(i, j))}</span>`; i = j; continue }
      if (text[i] === '"') { let j = i + 1; while (j < n && text[j] !== '"' && text[j] !== '\n') j += text[j] === '\\' ? 2 : 1; j = Math.min(n, j + 1); out += `<span class="st">${esc(text.slice(i, j))}</span>`; i = j; continue }
      const w = /^[A-Za-z_#][\w.'!?]*/.exec(text.slice(i, i + 64))
      if (w) { const s = w[0]; out += s === 'sorry' ? '<span class="so">sorry</span>' : KW.has(s) || s.startsWith('#') ? `<span class="kw">${esc(s)}</span>` : esc(s); i += s.length; continue }
      out += esc(text[i]); i++
    }
    return out
  }

  // ---------- Unicode input as in VS Code: \to → →, completed by space or tab ----------
  // (the table of Lean's VS Code extension, abbreviations.json of vscode-lean4, Apache 2.0; the old short list where Lean has no key)
  const ABBR = Object.assign({
    to: '→', r: '→', l: '←', '->': '→', '<-': '←', iff: '↔', lr: '↔', and: '∧', or: '∨', not: '¬', neg: '¬',
    forall: '∀', all: '∀', exists: '∃', ex: '∃', ne: '≠', '=n': '≠', le: '≤', ge: '≥', '<=': '≤', '>=': '≥',
    '<': '⟨', '>': '⟩', '.': '·', cdot: '·', circ: '∘', comp: '∘', times: '×', x: '×', in: '∈', notin: '∉', nin: '∉',
    sub: '⊆', subseteq: '⊆', ss: '⊂', subset: '⊂', cup: '∪', un: '∪', cap: '∩', inter: '∩', empty: '∅', emptyset: '∅',
    N: 'ℕ', Z: 'ℤ', Q: 'ℚ', R: 'ℝ', C: 'ℂ', nat: 'ℕ', int: 'ℤ', rat: 'ℚ', real: 'ℝ', inf: '∞', infty: '∞', infinity: '∞',
    sum: '∑', prod: '∏', sqrt: '√', '|': '|', fun: 'λ', lam: 'λ', lambda: 'λ', mapsto: '↦', '|->': '↦',
    a: 'α', b: 'β', g: 'γ', d: 'δ', e: 'ε', ep: 'ε', epsilon: 'ε', varepsilon: 'ε', th: 'θ', k: 'κ', la: 'λ', mu: 'μ', nu: 'ν',
    pi: 'π', s: 'σ', sigma: 'σ', t: 'τ', ph: 'φ', phi: 'φ', ps: 'ψ', o: 'ω', omega: 'ω', G: 'Γ', D: 'Δ', S: 'Σ', O: 'Ω',
    lfloor: '⌊', rfloor: '⌋', lceil: '⌈', rceil: '⌉', '0': '₀', '1': '₁', '2': '₂', '3': '₃', '4': '₄', n: 'ₙ',
    '^-1': '⁻¹', inv: '⁻¹', '-1': '⁻¹', top: '⊤', bot: '⊥', '|-': '⊢', vdash: '⊢', dvd: '∣', mid: '∣', '==': '≡', equiv: '≡',
    approx: '≈', '~': '∼', sim: '∼', nnreal: 'ℝ≥0', ennreal: 'ℝ≥0∞', norm: '‖', u: '↑', '|n': '∣',
  }, {"0":"₀","1":"₁","2":"₂","3":"₃","4":"₄","5":"₅","6":"₆","7":"₇","8":"₈","9":"₉","{}":"{$CURSOR}","{}_":"{$CURSOR}_","{{}}":"⦃$CURSOR⦄","[]":"[$CURSOR]","[]_":"[$CURSOR]_","[[]]":"⟦$CURSOR⟧","<>":"⟨$CURSOR⟩","()":"($CURSOR)","()_":"($CURSOR)_","^()":"⁽$CURSOR⁾","_()":"₍$CURSOR₎","([])'":"⟮$CURSOR⟯","(())":"⸨$CURSOR⸩","f<>":"‹$CURSOR›","f<<>>":"«$CURSOR»","h<>":"❰$CURSOR❱","[--]":"⁅$CURSOR⁆","||||":"‖$CURSOR‖","nnnorm":"‖$CURSOR‖₊","norm":"‖$CURSOR‖","floor":"⌊$CURSOR⌋","ceil":"⌈$CURSOR⌉","nfloor":"⌊$CURSOR⌋₊","nceil":"⌈$CURSOR⌉₊","s[]":"⦋$CURSOR⦌","simplex":"⦋$CURSOR⦌","\\":"\\","a":"α","b":"β","c":"χ","d":"↓","e":"ε","g":"γ","i":"∩","m":"μ","n":"\\n","o":"∘","p":"Π","t":"▸","r":"→","u":"↑","v":"∨","x":"×","-":"⁻¹","~":"∼",".":"·","*":"⋆","!":"¬","?":"¿","l":"←","<":"⟨",">":"⟩","O":"Ø","&":"⅋","A":"𝔸","C":"ℂ","D":"Δ","F":"𝔽","G":"Γ","H":"ℍ","I":"⋂","I0":"⋂₀","K":"𝕂","L":"Λ","N":"ℕ","P":"Π","Q":"ℚ","R":"ℝ","S":"Σ","U":"⋃","U0":"⋃₀","Z":"ℤ","#":"♯",":":"∶","|":"∣","rw":"▸","coe":"↑","be":"β","ga":"γ","de":"δ","ep":"ε","ze":"ζ","et":"η","th":"θ","io":"ι","ka":"κ","la":"λ","mu":"μ","nu":"ν","xi":"ξ","pi":"π","rh":"ρ","vsi":"ς","si":"σ","ta":"τ","ph":"φ","ch":"χ","ps":"ψ","om":"ω","`A":"À","'A":"Á","^{A}":"Â","~A":"Ã","\"A":"Ä","-{A}":"Ā","cC":"Ç","`E":"È","'E":"É","^{E}":"Ê","\"E":"Ë","-{E}":"Ē","`I":"Ì","'I":"Í","^{I}":"Î","\"I":"Ï","-{I}":"Ī","~N":"Ñ","`O":"Ò","'O":"Ó","^{O}":"Ô","~O":"Õ","\"O":"Ö","/O":"Ø","-{O}":"Ō","`U":"Ù","'U":"Ú","^{U}":"Û","\"U":"Ü","-{U}":"Ū","'Y":"Ý","`a":"à","'a":"á","^{a}":"â","~a":"ã","\"a":"ä","-{a}":"ā","cc":"ç","`e":"è","'e":"é","^{e}":"ê","\"e":"ë","-{e}":"ē","`i":"ì","'i":"í","^{i}":"î","\"i":"ï","-{i}":"ī","~{n}":"ñ","`o":"ò","'o":"ó","^{o}":"ô","~o":"õ","\"o":"ö","/o":"ø","-{o}":"ō","`u":"ù","'u":"ú","^{u}":"û","\"u":"ü","-{u}":"ū","'y":"ý","\"y":"ÿ","/L":"Ł","note":"♩","not":"¬","notin":"∉","notlt":"≮","nomisma":"𐆎","nin":"∉","nni":"∌","ni":"∋","nattrans":"⟹","nat_trans":"⟹","natural":"♮","nat":"ℕ","naira":"₦","nabla":"∇","napprox":"≉","numero":"№","nLeftarrow":"⇍","nLeftrightarrow":"⇎","nRightarrow":"⇏","nVDash":"⊯","nVdash":"⊮","ncong":"≇","nearrow":"↗","neg":"¬","nequiv":"≢","neq":"≠","nexists":"∄","ne":"≠","ngeqq":"≱","ngeqslant":"≱","ngeq":"≱","ngtr":"≯","nleftarrow":"↚","nleftrightarrow":"↮","nleqq":"≰","nleqslant":"≰","nleq":"≰","nless":"≮","nmid":"∤","nparallel":"∦","npreceq":"⋠","nprec":"⊀","nrightarrow":"↛","nshortmid":"∤","nsimeq":"≄","nsim":"≁","nsubseteqq":"⊈","nsubseteq":"⊈","nsubset":"⊄","nsucceq":"⋡","nsucc":"⊁","nsupseteqq":"⊉","nsupseteq":"⊉","nsupset":"⊅","ntrianglelefteq":"⋬","ntriangleleft":"⋪","ntrianglerighteq":"⋭","ntriangleright":"⋫","nvDash":"⊭","nvdash":"⊬","nwarrow":"↖","eqn":"≠","equiv":"≃","eqcirc":"≖","eqcolon":"≕","eqslantgtr":"⋝","eqslantless":"⋜","entails":"⊢","en":"–","exn":"∄","exists":"∃","ex":"∃","emptyset":"∅","empty":"∅","em":"—","epsilon":"ε","eps":"ε","euro":"€","eta":"η","ell":"ℓ","iso":"≅","in":"∈","inn":"∉","inter":"∩","intercal":"⊺","intersection":"∩","integral":"∫","integral-":"⨍","int":"ℤ","inv":"⁻¹","increment":"∆","inf":"⊓","infi":"⨅","infty":"∞","iff":"↔","imp":"→","imath":"ı","iota":"ι","=n":"≠","==n":"≢","===":"≣","==>":"⟹","==":"≡","=:":"≕","=o":"≗","=>n":"⇏","=>":"⇒","~n":"≁","~~n":"≉","~~~":"≋","~~-":"≊","~~":"≈","~-n":"≄","~-":"≃","~=n":"≇","~=":"≅","homotopy":"∼","hom":"⟶","hori":"ϩ","hookleftarrow":"↩","hookrightarrow":"↪","hryvnia":"₴","heta":"ͱ","heartsuit":"♥","hbar":"ℏ",":t":"⦂",":~":"∻",":=":"≔","::-":"∺","::":"∷","-~":"≂","-|":"⊣","-1":"⁻¹","^-1":"⁻¹","-2":"⁻²","-3":"⁻³","-:":"∹","->n":"↛","->":"→","--x3e":"⟶","---":"─","--=":"═","--_":"━","--.":"╌","-o":"⊸",".=.":"≑",".=":"≐",".+":"∔",".-":"∸","...":"⋯","(=":"≘","(b":"⟅","and=":"≙","and":"∧","an":"∧","angle":"∠","rightangle":"∟","angstrom":"Å","all":"∀","allf":"∀ᶠ","all^f":"∀ᶠ","allm":"∀ᵐ","all^m":"∀ᵐ","alpha":"α","aleph":"ℵ","aleph0":"ℵ₀","asterisk":"⁎","ast":"∗","asymp":"≍","apl":"⌶","approxeq":"≊","approx":"≈","aa":"å","ae":"æ","austral":"₳","amalg":"∐","average":"⨍","-int":"⨍","or=":"≚","ordfeminine":"ª","ordmasculine":"º","or":"∨","oplus":"⊕","od":"ᵒᵈ","orderdual":"ᵒᵈ","addopposite":"ᵃᵒᵖ","aop":"ᵃᵒᵖ","mulopposite":"ᵐᵒᵖ","mop":"ᵐᵒᵖ","opposite":"ᵒᵖ","op":"ᵒᵖ","o+":"⊕","o--":"⊖","o-":"⊝","ox":"⊗","o/":"⊘","o.":"⊙","oo":"⊚","o*":"∘*","o=":"⊜","oe":"œ","octagonal":"🛑","ohm":"Ω","ounce":"℥","omega":"ω","omicron":"ο","ominus":"⊖","odot":"⊙","oint":"∮","oiint":"∯","oslash":"⊘","otimes":"⊗","tensorproduct":"⊗","pitensorproduct":"⨂","tensorpower":"⨂","pd":"∂","*=":"≛","t=":"≜","tint":"∯","transport":"▹","trans":"▹","triangledown":"▿","trianglelefteq":"⊴","triangleleft":"◃","triangleq":"≜","trianglerighteq":"⊵","triangleright":"▹","triangle":"▵","tr":"⬝","tb":"◂","twoheadleftarrow":"↞","twoheadrightarrow":"↠","tw":"◃","tie":"⁀","times":"×","theta":"θ","therefore":"∴","thickapprox":"≈","thicksim":"∼","telephone":"℡","typecolon":"⦂","tenge":"₸","textmusicalnote":"♪","textmu":"µ","textfractionsolidus":"⁄","textbaht":"฿","textdied":"✝","textdiscount":"⁒","textcolonmonetary":"₡","textcircledP":"℗","textwon":"₩","textnaira":"₦","textnumero":"№","textpeso":"₱","textpertenthousand":"‱","textlira":"₤","textlquill":"⁅","textrecipe":"℞","textreferencemark":"※","textrquill":"⁆","textinterrobang":"‽","textestimated":"℮","textopenbullet":"◦","tugrik":"₮","tau":"τ","top":"⊤","to":"→","to0":"→₀","r0":"→₀","to_0":"→₀","r_0":"→₀","finsupp":"→₀","to1":"→₁","r1":"→₁","to_1":"→₁","r_1":"→₁","l1":"→₁","to1s":"→₁ₛ","r1s":"→₁ₛ","to_1s":"→₁ₛ","r_1s":"→₁ₛ","l1simplefunc":"→₁ₛ","toa":"→ₐ","ra":"→ₐ","to_a":"→ₐ","r_a":"→ₐ","alghom":"→ₐ","tob":"→ᵇ","rb":"→ᵇ","to^b":"→ᵇ","r^b":"→ᵇ","boundedcontinuousfunction":"→ᵇ","tol":"→ₗ","rl":"→ₗ","to_l":"→ₗ","r_l":"→ₗ","linearmap":"→ₗ","tosl":"→ₛₗ","rsl":"→ₛₗ","to_sl":"→ₛₗ","r_sl":"→ₛₗ","semilinearmap":"→ₛₗ","tom":"→ₘ","rm":"→ₘ","to_m":"→ₘ","r_m":"→ₘ","aeeqfun":"→ₘ","rp":"→ₚ","to_p":"→ₚ","r_p":"→ₚ","dfinsupp":"→ₚ","tos":"→ₛ","rs":"→ₛ","to_s":"→ₛ","r_s":"→ₛ","simplefunc":"→ₛ","heyting":"⇨","himp":"⇨","hnot":"￢","covers":"⋖","covby":"⋖","wcovby":"⩿","wcovers":"⩿","def=":"≝","defs":"≙","degree":"°","dei":"ϯ","delta":"δ","doteqdot":"≑","doteq":"≐","dotplus":"∔","dotsquare":"⊡","dot":"·","dong":"₫","downarrow":"↓","downdownarrows":"⇊","downleftharpoon":"⇃","downrightharpoon":"⇂","dr-":"↘","dr=":"⇘","drachma":"₯","dr":"↘","dl-":"↙","dl=":"⇙","dl":"↙","d-2":"⇊","d-u-":"⇵","d-|":"↧","d-":"↓","d==":"⟱","d=":"⇓","dd-":"↡","ddagger":"‡","ddag":"‡","ddots":"⋱","dz":"↯","dib":"◆","diw":"◇","di.":"◈","die":"⚀","division":"÷","divideontimes":"⋇","div":"÷","diameter":"⌀","diamondsuit":"♢","diamond":"⋄","digamma":"ϝ","di":"◆","dagger":"†","dag":"†","daleth":"ℸ","dashv":"⊣","dh":"ð","dvd":"∣","m=":"≞","meet":"⊓","member":"∈","mem":"∈","measuredangle":"∡","ma":"↦","mapsto":"↦","male":"♂","maltese":"✠","manat":"₼","mathscr{I}":"ℐ","minus":"−","mill":"₥","micro":"µ","mid":"∣","multiplication":"×","multimap":"⊸","mho":"℧","models":"⊧","mp":"∓","?=":"≟","??":"⁇","?!":"‽","prohibited":"🛇","prod":"∏","propto":"∝","precapprox":"≾","preceq":"≼","precnapprox":"⋨","precnsim":"⋨","precsim":"≾","prec":"≺","preim":"⁻¹'","preimage":"⁻¹'","prime":"′","pr":"↣","powerset":"𝒫","pounds":"£","pound":"£","pab":"▰","paw":"▱","partnership":"㉐","partial":"∂","paragraph":"¶","parallel":"∥","pa":"▰","pm":"±","perp":"⟂","^perp":"ᗮ","permil":"‰","per":"⅌","peso":"₱","peseta":"₧","pilcrow":"¶","pitchfork":"⋔","psi":"ψ","phi":"φ","leqn":"≰","leqq":"≦","leqslant":"≤","leq":"≤","len":"≰","leadsto":"↝","leftarrowtail":"↢","leftarrow":"←","leftharpoondown":"↽","leftharpoonup":"↼","leftleftarrows":"⇇","leftrightarrows":"⇆","leftrightarrow":"↔","leftrightharpoons":"⇋","leftrightsquigarrow":"↭","leftthreetimes":"⋋","lessapprox":"≲","lessdot":"⋖","lesseqgtr":"⋚","lesseqqgtr":"⋚","lessgtr":"≶","lesssim":"≲","le":"≤","lub":"⊔","lr--":"⟷","lr-n":"↮","lr-":"↔","lr=n":"⇎","lr=":"⇔","lr~":"↭","lrcorner":"⌟","lr":"↔","l-2":"⇇","l-r-":"⇆","l--":"⟵","l-n":"↚","l-|":"↤","l->":"↢","l-":"←","l==":"⇚","l=n":"⇍","l=":"⇐","l~":"↜","ll-":"↞","llcorner":"⌞","llbracket":"〚","ll":"≪","lbag":"⟅","lambda":"λ","lamda":"λ","lam":"λ","lari":"₾","langle":"⟨","lira":"₤","lceil":"⌈","ldots":"…","ldq":"“","ldata":"《","lfloor":"⌊","lf":"⧏","<|":"⧏","lhd":"◁","lnapprox":"⋦","lneqq":"≨","lneq":"≨","lnsim":"⋦","lnot":"¬","longleftarrow":"⟵","longleftrightarrow":"⟷","longrightarrow":"⟶","looparrowleft":"↫","looparrowright":"↬","lozenge":"✧","lq":"‘","ltimes":"⋉","lvertneqq":"≨","geqn":"≱","geqq":"≧","geqslant":"≥","geq":"≥","gen":"≱","gets":"←","ge":"≥","glb":"⊓","glqq":"„","glq":"‚","guarani":"₲","gangia":"ϫ","gamma":"γ","ggg":"⋙","gg":"≫","gimel":"ℷ","gnapprox":"⋧","gneqq":"≩","gneq":"≩","gnsim":"⋧","gtrapprox":"≳","gtrdot":"⋗","gtreqless":"⋛","gtreqqless":"⋛","gtrless":"≷","gtrsim":"≳","gvertneqq":"≩","grqq":"“","grq":"‘","<=n":"≰","<=>n":"⇎","<=>":"⇔","<=":"≤","<~nn":"≴","<~n":"⋦","<~":"≲","<:":"⋖",":>":"⋗","<->n":"↮","<->":"↔","<--x3e":"⟷","<--":"⟵","<-n":"↚","<-":"←","<<":"⟪",">=n":"≱",">=":"≥",">n":"≯",">~nn":"≵",">~n":"⋧",">~":"≳",">>":"⟫","root":"√","scissor":"✂","ssubn":"⊄","ssub":"⊂","ssupn":"⊅","ssup":"⊃","ssqub":"⊏","ssqup":"⊐","ss":"⊆","subn":"⊈","subseteqq":"⊆","subseteq":"⊆","subsetneqq":"⊊","subsetneq":"⊊","subset":"⊆","ssubset":"⊂","sub":"⊆","supn":"⊉","supseteqq":"⊇","supseteq":"⊇","supsetneqq":"⊋","supsetneq":"⊋","supset":"⊇","ssupset":"⊃","sUnion":"⋃₀","sInter":"⋂₀","sup":"⊔","supr":"⨆","surd3":"∛","surd4":"∜","surd":"√","succapprox":"≿","succcurlyeq":"≽","succeq":"≽","succnapprox":"⋩","succnsim":"⋩","succsim":"≿","succ":"≻","sum":"∑","specializes":"⤳","~>":"⤳","squbn":"⋢","squb":"⊑","squpn":"⋣","squp":"⊒","square":"□","squigarrowright":"⇝","sqb":"■","sqw":"□","sq.":"▣","sqo":"▢","sqcap":"⊓","sqcup":"⊔","sqrt":"√","sqsubseteq":"⊑","sqsubset":"⊏","sqsupseteq":"⊒","sqsupset":"⊐","sq":"◾","sy":"⁻¹","symmdiff":"∆","st4":"✦","st6":"✶","st8":"✴","st12":"✹","stigma":"ϛ","star":"⋆","straightphi":"φ","st":"⋆","spesmilo":"₷","span":"∙","spadesuit":"♠","sphericalangle":"∢","section":"§","searrow":"↘","setminus":"\\","san":"ϻ","sampi":"ϡ","shortmid":"∣","sho":"ϸ","shima":"ϭ","shei":"ϣ","sharp":"♯","sigma":"σ","simeq":"≃","sim":"∼","sbs":"﹨","smallamalg":"∐","smallsetminus":"∖","smallsmile":"⌣","smile":"⌣","smul":"•","swarrow":"↙","Tr":"◀","Tb":"◀","Tw":"◁","Tau":"Τ","Theta":"Θ","TH":"Þ","union":"∪","undertie":"‿","uncertainty":"⯑","un":"∪","u+":"⊎","u.":"⊍","ud-|":"↨","ud-":"↕","ud=":"⇕","ud":"↕","ul-":"↖","ul=":"⇖","ulcorner":"⌜","ul":"↖","ur-":"↗","ur=":"⇗","urcorner":"⌝","ur":"↗","u-2":"⇈","u-d-":"⇅","u-|":"↥","u-":"↑","u==":"⟰","u=":"⇑","uu-":"↟","upsilon":"υ","uparrow":"↑","updownarrow":"↕","upleftharpoon":"↿","uplus":"⊎","uprightharpoon":"↾","upuparrows":"⇈","And":"⋀","AA":"Å","AE":"Æ","Alpha":"Α","Or":"⋁","O+":"⨁","directsum":"⨁","Ox":"⨂","O.":"⨀","O*":"⍟","OE":"Œ","Omega":"Ω","Omicron":"Ο","Int":"ℤ","Inter":"⋂","bInter":"⋂","Iota":"Ι","Im":"ℑ","Un":"⋃","Union":"⋃","bUnion":"⋃","U+":"⨄","U.":"⨃","Upsilon":"Υ","Uparrow":"⇑","Updownarrow":"⇕","Gl-":"ƛ","Gl":"λ","Gangia":"Ϫ","Gamma":"Γ","Glb":"⨅","Ga":"α","GA":"Α","Gb":"β","GB":"Β","Gg":"γ","GG":"Γ","Gd":"δ","GD":"Δ","Ge":"ε","GE":"Ε","Gz":"ζ","GZ":"Ζ","Gth":"θ","Gt":"τ","GTH":"Θ","GT":"Τ","Gi":"ι","GI":"Ι","Gk":"κ","GK":"Κ","GL":"Λ","Gm":"μ","GM":"Μ","Gn":"ν","GN":"Ν","Gx":"ξ","GX":"Ξ","Gr":"ρ","GR":"Ρ","Gs":"σ","GS":"Σ","Gu":"υ","GU":"Υ","Gf":"φ","GF":"Φ","Gc":"χ","GC":"Χ","Gp":"ψ","GP":"Ψ","Go":"ω","GO":"Ω","Inf":"⨅","Join":"⨆","Lub":"⨆","Lambda":"Λ","Lamda":"Λ","Leftarrow":"⇐","Leftrightarrow":"⇔","Letter":"✉","Lleftarrow":"⇚","Ll":"⋘","Longleftarrow":"⇐","Longleftrightarrow":"⇔","Longrightarrow":"⇒","Meet":"⨅","Sup":"⨆","Sqcap":"⨅","Sqcup":"⨆","Lsh":"↰","|-n":"⊬","|-":"⊢","|=n":"⊭","|=":"⊨","|->":"↦","|=>":"⇰","||-n":"⊮","||-":"⊩","||=n":"⊯","||=":"⊫","|||-":"⊪","||":"‖","fuzzy":"‖","|n":"∤","Com":"ℂ","Chi":"Χ","Cap":"⋒","Cup":"⋓","cul":"⌜","cuL":"⌈","currency":"¤","curlyeqprec":"⋞","curlyeqsucc":"⋟","curlypreceq":"≼","curlyvee":"⋎","curlywedge":"⋏","curvearrowleft":"↶","curvearrowright":"↷","cur":"⌝","cuR":"⌉","cup":"∪","cu":"⌜","cll":"⌞","clL":"⌊","clr":"⌟","clR":"⌋","clubsuit":"♣","cl":"⌞","construction":"🚧","cong":"≅","con":"⬝","compl":"ᶜ","complement":"ᶜ","complementprefix":"∁","Complement":"∁","comp":"∘","com":"ℂ","coloneq":"≔","colon":"₡","copyright":"©","cdots":"⋯","cdot":"·","cib":"●","ciw":"○","ci..":"◌","ci.":"◎","ciO":"◯","circeq":"≗","circlearrowleft":"↺","circlearrowright":"↻","circledR":"®","circledS":"Ⓢ","circledast":"⊛","circledcirc":"⊚","circleddash":"⊝","circ":"∘","ci":"●","centerdot":"·","cent":"¢","cedi":"₵","celsius":"℃","ce":"ȩ","checkmark":"✓","chi":"χ","cruzeiro":"₢","caution":"☡","cap":"∩","qed":"∎","quot":"⧸","bigsolidus":"⧸","/":"⧸","+ ":"⊹","b+":"⊞","b-":"⊟","bx":"⊠","b.":"⊡","bn":"ℕ","bz":"ℤ","bq":"ℚ","brokenbar":"¦","br":"ℝ","bc":"ℂ","bp":"ℙ","bb":"𝔹","bsum":"⅀","b0":"𝟘","b1":"𝟙","b2":"𝟚","b3":"𝟛","b4":"𝟜","b5":"𝟝","b6":"𝟞","b7":"𝟟","b8":"𝟠","b9":"𝟡","sb0":"𝟬","sb1":"𝟭","sb2":"𝟮","sb3":"𝟯","sb4":"𝟰","sb5":"𝟱","sb6":"𝟲","sb7":"𝟳","sb8":"𝟴","sb9":"𝟵","bub":"•","buw":"◦","but":"‣","bumpeq":"≏","bu":"•","biohazard":"☣","bihimp":"⇔","bigcap":"⋂","bigcirc":"◯","bigcoprod":"∐","bigcup":"⋃","bigglb":"⨅","biginf":"⨅","bigjoin":"⨆","biglub":"⨆","bigmeet":"⨅","bigsqcap":"⨅","bigsqcup":"⨆","bigstar":"★","bigsup":"⨆","bigtriangledown":"▽","bigtriangleup":"△","bigvee":"⋁","bigwedge":"⋀","beta":"β","beth":"ℶ","between":"≬","because":"∵","backcong":"≌","backepsilon":"∍","backprime":"‵","backsimeq":"⋍","backsim":"∽","barwedge":"⊼","blacklozenge":"✦","blacksquare":"▪","blacksmiley":"☻","blacktriangledown":"▾","blacktriangleleft":"◂","blacktriangleright":"▸","blacktriangle":"▴","bot":"⊥","^bot":"ᗮ","bowtie":"⋈","boxminus":"⊟","boxmid":"◫","hcomp":"◫","boxplus":"⊞","boxtimes":"⊠","join":"⊔","r-2":"⇉","r-3":"⇶","r-l-":"⇄","r--":"⟶","r-n":"↛","r-|":"↦","r->":"↣","r-o":"⊸","r-":"→","r==":"⇛","r=n":"⇏","r=":"⇒","r~":"↝","rr-":"↠","reb":"▬","rew":"▭","real":"ℝ","registered":"®","re":"▬","rbag":"⟆","rat":"ℚ","radioactive":"☢","rrbracket":"〛","rangle":"⟩","rq":"’","rightarrowtail":"↣","rightarrow":"→","rightharpoondown":"⇁","rightharpoonup":"⇀","rightleftarrows":"⇄","rightleftharpoons":"⇌","rightrightarrows":"⇉","rightthreetimes":"⋌","risingdotseq":"≓","ruble":"₽","rupee":"₨","rho":"ρ","rhd":"▷","rceil":"⌉","rfloor":"⌋","rtimes":"⋊","rdq":"”","rdata":"》","functor":"⥤","fun":"λ","f<<":"«","f>>":"»","f<":"‹","f>":"›","h<":"❰","h>":"❱","finprod":"∏ᶠ","finsum":"∑ᶠ","frac12":"½","frac13":"⅓","frac14":"¼","frac15":"⅕","frac16":"⅙","frac18":"⅛","frac1":"⅟","frac23":"⅔","frac25":"⅖","frac34":"¾","frac35":"⅗","frac38":"⅜","frac45":"⅘","frac56":"⅚","frac58":"⅝","frac78":"⅞","frac":"¼","frown":"⌢","frqq":"»","frq":"›","female":"♀","fei":"ϥ","facsimile":"℻","fallingdotseq":"≒","flat":"♭","flqq":"«","flq":"‹","forall":"∀",")b":"⟆","[[":"⟦","]]":"⟧","{{":"⦃","}}":"⦄","((":"⸨","))":"⸩","([":"⟮","])":"⟯","Xi":"Ξ","Nat":"ℕ","Nu":"Ν","Zeta":"Ζ","Rat":"ℚ","Real":"ℝ","Re":"ℜ","Rho":"Ρ","Rightarrow":"⇒","Rrightarrow":"⇛","Rsh":"↱","Fei":"Ϥ","Frowny":"☹","Hori":"Ϩ","Heta":"Ͱ","Khei":"Ϧ","Koppa":"Ϟ","Kappa":"Κ","^a":"ᵃ","^b":"ᵇ","^c":"ᶜ","^d":"ᵈ","^e":"ᵉ","^f":"ᶠ","^g":"ᵍ","^h":"ʰ","^i":"ⁱ","^j":"ʲ","^k":"ᵏ","^l":"ˡ","^m":"ᵐ","^n":"ⁿ","^o":"ᵒ","^p":"ᵖ","^r":"ʳ","^s":"ˢ","^t":"ᵗ","^u":"ᵘ","^v":"ᵛ","^w":"ʷ","^x":"ˣ","^y":"ʸ","^z":"ᶻ","^A":"ᴬ","^B":"ᴮ","^C":"ꟲ","^D":"ᴰ","^E":"ᴱ","^F":"ꟳ","^G":"ᴳ","^H":"ᴴ","^I":"ᴵ","^J":"ᴶ","^K":"ᴷ","^L":"ᴸ","^M":"ᴹ","^N":"ᴺ","^O":"ᴼ","^P":"ᴾ","^Q":"ꟴ","^R":"ᴿ","^S":"꟱","^T":"ᵀ","^U":"ᵁ","^V":"ⱽ","^W":"ᵂ","^0":"⁰","^1":"¹","^2":"²","^3":"³","^4":"⁴","^5":"⁵","^6":"⁶","^7":"⁷","^8":"⁸","^9":"⁹","^)":"⁾","^(":"⁽","^=":"⁼","^+":"⁺","^o_":"º","^-":"⁻","^a_":"ª","^uhook":"ꭟ","^ubar":"ᶶ","^upsilon":"ᶷ","^ltilde":"ꭞ","^ls":"ꭝ","^lhook":"ᶪ","^lretroflexhook":"ᶩ","^oe":"ꟹ","^heng":"ꭜ","^hhook":"ʱ","^hwithhook":"ʱ","^Hstroke":"ꟸ","^theta":"ᶿ","^turnedv":"ᶺ","^turnedmleg":"ᶭ","^turnedm":"ᵚ","^turnedh":"ᶣ","^turnedalpha":"ᶛ","^turnedae":"ᵆ","^turneda":"ᵄ","^turnedi":"ᵎ","^turnede":"ᵌ","^turnedrhook":"ʵ","^turnedrwithhook":"ʵ","^turnedr":"ʴ","^twithpalatalhook":"ᶵ","^otop":"ᵔ","^ezh":"ᶾ","^esh":"ᶴ","^eth":"ᶞ","^eng":"ᵑ","^zcurl":"ᶽ","^zretroflexhook":"ᶼ","^vhook":"ᶹ","^Ismall":"ᶦ","^Lsmall":"ᶫ","^Nsmall":"ᶰ","^Usmall":"ᶸ","^Istroke":"ᶧ","^Rinverted":"ʶ","^ccurl":"ᶝ","^chi":"ᵡ","^shook":"ᶳ","^gscript":"ᶢ","^schwa":"ᵊ","^usideways":"ᵙ","^phi":"ᶲ","^obarred":"ᶱ","^beta":"ᵝ","^obottom":"ᵕ","^nretroflexhook":"ᶯ","^nlefthook":"ᶮ","^mhook":"ᶬ","^jtail":"ᶨ","^iota":"ᶥ","^istroke":"ᶤ","^ereversedopen":"ᶟ","^stop":"ˤ","^varphi":"ᵠ","^vargamma":"ᵞ","^gamma":"ˠ","^ain":"ᵜ","^alpha":"ᵅ","^oopen":"ᵓ","^eopen":"ᵋ","^Ou":"ᴽ","^Nreversed":"ᴻ","^Ereversed":"ᴲ","^Bbarred":"ᴯ","^Ae":"ᴭ","^SM":"℠","^TEL":"℡","^TM":"™","_a":"ₐ","_c":"𞁞","_e":"ₑ","_h":"ₕ","_i":"ᵢ","_j":"ⱼ","_k":"ₖ","_l":"ₗ","_m":"ₘ","_n":"ₙ","_o":"ₒ","_p":"ₚ","_r":"ᵣ","_s":"ₛ","_t":"ₜ","_u":"ᵤ","_v":"ᵥ","_w":"₝","_x":"ₓ","_y":"₞","_z":"₟","_0":"₀","_1":"₁","_2":"₂","_3":"₃","_4":"₄","_5":"₅","_6":"₆","_7":"₇","_8":"₈","_9":"₉","_)":"₎","_(":"₍","_=":"₌","_+":"₊","_-":"₋","!!":"‼","!?":"⁉","San":"Ϻ","Sampi":"Ϡ","Sho":"Ϸ","Shima":"Ϭ","Shei":"Ϣ","Stigma":"Ϛ","Sigma":"Σ","Subset":"⋐","Supset":"⋑","Smiley":"☺","Psi":"Ψ","Phi":"Φ","Pi":"Π","Pi0":"Π₀","P0":"Π₀","Pi_0":"Π₀","P_0":"Π₀","bfA":"𝐀","bfB":"𝐁","bfC":"𝐂","bfD":"𝐃","bfE":"𝐄","bfF":"𝐅","bfG":"𝐆","bfH":"𝐇","bfI":"𝐈","bfJ":"𝐉","bfK":"𝐊","bfL":"𝐋","bfM":"𝐌","bfN":"𝐍","bfO":"𝐎","bfP":"𝐏","bfQ":"𝐐","bfR":"𝐑","bfS":"𝐒","bfT":"𝐓","bfU":"𝐔","bfV":"𝐕","bfW":"𝐖","bfX":"𝐗","bfY":"𝐘","bfZ":"𝐙","bfa":"𝐚","bfb":"𝐛","bfc":"𝐜","bfd":"𝐝","bfe":"𝐞","bff":"𝐟","bfg":"𝐠","bfh":"𝐡","bfi":"𝐢","bfj":"𝐣","bfk":"𝐤","bfl":"𝐥","bfm":"𝐦","bfn":"𝐧","bfo":"𝐨","bfp":"𝐩","bfq":"𝐪","bfr":"𝐫","bfs":"𝐬","bft":"𝐭","bfu":"𝐮","bfv":"𝐯","bfw":"𝐰","bfx":"𝐱","bfy":"𝐲","bfz":"𝐳","MiA":"𝐴","MiB":"𝐵","MiC":"𝐶","MiD":"𝐷","MiE":"𝐸","MiF":"𝐹","MiG":"𝐺","MiH":"𝐻","MiI":"𝐼","MiJ":"𝐽","MiK":"𝐾","MiL":"𝐿","MiM":"𝑀","MiN":"𝑁","MiO":"𝑂","MiP":"𝑃","MiQ":"𝑄","MiR":"𝑅","MiS":"𝑆","MiT":"𝑇","MiU":"𝑈","MiV":"𝑉","MiW":"𝑊","MiX":"𝑋","MiY":"𝑌","MiZ":"𝑍","Mia":"𝑎","Mib":"𝑏","Mic":"𝑐","Mid":"𝑑","Mie":"𝑒","Mif":"𝑓","Mig":"𝑔","Mii":"𝑖","Mij":"𝑗","Mik":"𝑘","Mil":"𝑙","Mim":"𝑚","Min":"𝑛","Mio":"𝑜","Mip":"𝑝","Miq":"𝑞","Mir":"𝑟","Mis":"𝑠","Mit":"𝑡","Miu":"𝑢","Miv":"𝑣","Miw":"𝑤","Mix":"𝑥","Miy":"𝑦","Miz":"𝑧","MIA":"𝑨","MIB":"𝑩","MIC":"𝑪","MID":"𝑫","MIE":"𝑬","MIF":"𝑭","MIG":"𝑮","MIH":"𝑯","MII":"𝑰","MIJ":"𝑱","MIK":"𝑲","MIL":"𝑳","MIM":"𝑴","MIN":"𝑵","MIO":"𝑶","MIP":"𝑷","MIQ":"𝑸","MIR":"𝑹","MIS":"𝑺","MIT":"𝑻","MIU":"𝑼","MIV":"𝑽","MIW":"𝑾","MIX":"𝑿","MIY":"𝒀","MIZ":"𝒁","MIa":"𝒂","MIb":"𝒃","MIc":"𝒄","MId":"𝒅","MIe":"𝒆","MIf":"𝒇","MIg":"𝒈","MIh":"𝒉","MIi":"𝒊","MIj":"𝒋","MIk":"𝒌","MIl":"𝒍","MIm":"𝒎","MIn":"𝒏","MIo":"𝒐","MIp":"𝒑","MIq":"𝒒","MIr":"𝒓","MIs":"𝒔","MIt":"𝒕","MIu":"𝒖","MIv":"𝒗","MIw":"𝒘","MIx":"𝒙","MIy":"𝒚","MIz":"𝒛","McA":"𝒜","McB":"ℬ","McC":"𝒞","McD":"𝒟","McE":"ℰ","McF":"ℱ","McG":"𝒢","McH":"ℋ","McI":"ℐ","McJ":"𝒥","McK":"𝒦","McL":"ℒ","McM":"ℳ","McN":"𝒩","McO":"𝒪","McP":"𝒫","McQ":"𝒬","McR":"ℛ","McS":"𝒮","McT":"𝒯","McU":"𝒰","McV":"𝒱","McW":"𝒲","McX":"𝒳","McY":"𝒴","McZ":"𝒵","Mca":"𝒶","Mcb":"𝒷","Mcc":"𝒸","Mcd":"𝒹","Mce":"ℯ","Mcf":"𝒻","Mcg":"ℊ","Mch":"𝒽","Mci":"𝒾","Mcj":"𝒿","Mck":"𝓀","Mcl":"𝓁","Mcm":"𝓂","Mcn":"𝓃","Mco":"ℴ","Mcp":"𝓅","Mcq":"𝓆","Mcr":"𝓇","Mcs":"𝓈","Mct":"𝓉","Mcu":"𝓊","Mcv":"𝓋","Mcw":"𝓌","Mcx":"𝓍","Mcy":"𝓎","Mcz":"𝓏","MCA":"𝓐","MCB":"𝓑","MCC":"𝓒","MCD":"𝓓","MCE":"𝓔","MCF":"𝓕","MCG":"𝓖","MCH":"𝓗","MCI":"𝓘","MCJ":"𝓙","MCK":"𝓚","MCL":"𝓛","MCM":"𝓜","MCN":"𝓝","MCO":"𝓞","MCP":"𝓟","MCQ":"𝓠","MCR":"𝓡","MCS":"𝓢","MCT":"𝓣","MCU":"𝓤","MCV":"𝓥","MCW":"𝓦","MCX":"𝓧","MCY":"𝓨","MCZ":"𝓩","MCa":"𝓪","MCb":"𝓫","MCc":"𝓬","MCd":"𝓭","MCe":"𝓮","MCf":"𝓯","MCg":"𝓰","MCh":"𝓱","MCi":"𝓲","MCj":"𝓳","MCk":"𝓴","MCl":"𝓵","MCm":"𝓶","MCn":"𝓷","MCo":"𝓸","MCp":"𝓹","MCq":"𝓺","MCr":"𝓻","MCs":"𝓼","MCt":"𝓽","MCu":"𝓾","MCv":"𝓿","MCw":"𝔀","MCx":"𝔁","MCy":"𝔂","MCz":"𝔃","MfA":"𝔄","MfB":"𝔅","MfC":"ℭ","MfD":"𝔇","MfE":"𝔈","MfF":"𝔉","MfG":"𝔊","MfH":"ℌ","MfI":"ℑ","MfJ":"𝔍","MfK":"𝔎","MfL":"𝔏","MfM":"𝔐","MfN":"𝔑","MfO":"𝔒","MfP":"𝔓","MfQ":"𝔔","MfR":"ℜ","MfS":"𝔖","MfT":"𝔗","MfU":"𝔘","MfV":"𝔙","MfW":"𝔚","MfX":"𝔛","MfY":"𝔜","MfZ":"ℨ","Mfa":"𝔞","Mfb":"𝔟","Mfc":"𝔠","Mfd":"𝔡","Mfe":"𝔢","Mff":"𝔣","Mfg":"𝔤","Mfh":"𝔥","Mfi":"𝔦","Mfj":"𝔧","Mfk":"𝔨","Mfl":"𝔩","Mfm":"𝔪","Mfn":"𝔫","Mfo":"𝔬","Mfp":"𝔭","Mfq":"𝔮","Mfr":"𝔯","Mfs":"𝔰","Mft":"𝔱","Mfu":"𝔲","Mfv":"𝔳","Mfw":"𝔴","Mfx":"𝔵","Mfy":"𝔶","Mfz":"𝔷","yen":"¥","varrho":"ϱ","varkappa":"ϰ","varkai":"ϗ","varnothing":"∅","varpi":"ϖ","varphi":"ϕ","varprime":"′","varpropto":"∝","vartheta":"ϑ","vartriangleleft":"⊲","vartriangleright":"⊳","varbeta":"ϐ","varsigma":"ς","veebar":"⊻","vee":"∨","ve":"ě","vE":"Ě","vdash":"⊢","vdots":"⋮","vd":"ď","vDash":"⊨","vD":"Ď","vc":"č","vC":"Č","koppa":"ϟ","kip":"₭","ki":"į","kI":"Į","kelvin":"K","kappa":"κ","khei":"ϧ","warning":"⚠","won":"₩","wedge":"∧","wp":"℘","wr":"≀","Dei":"Ϯ","Delta":"Δ","Digamma":"Ϝ","Diamond":"◇","Downarrow":"⇓","DH":"Ð","zeta":"ζ","Eta":"Η","Epsilon":"Ε","Beta":"Β","Box":"□","Bumpeq":"≎","bbA":"𝔸","bbB":"𝔹","bbC":"ℂ","bbD":"𝔻","bbE":"𝔼","bbF":"𝔽","bbG":"𝔾","bbH":"ℍ","bbI":"𝕀","bbJ":"𝕁","bbK":"𝕂","bbL":"𝕃","bbM":"𝕄","bbN":"ℕ","bbO":"𝕆","bbP":"ℙ","bbQ":"ℚ","bbR":"ℝ","bbS":"𝕊","bbT":"𝕋","bbU":"𝕌","bbV":"𝕍","bbW":"𝕎","bbX":"𝕏","bbY":"𝕐","bbZ":"ℤ","bba":"𝕒","bbb":"𝕓","bbc":"𝕔","bbd":"𝕕","bbe":"𝕖","bbf":"𝕗","bbg":"𝕘","bbh":"𝕙","bbi":"𝕚","bbj":"𝕛","bbk":"𝕜","bbl":"𝕝","bbm":"𝕞","bbn":"𝕟","bbo":"𝕠","bbp":"𝕡","bbq":"𝕢","bbr":"𝕣","bbs":"𝕤","bbt":"𝕥","bbu":"𝕦","bbv":"𝕧","bbw":"𝕨","bbx":"𝕩","bby":"𝕪","bbz":"𝕫","Rge0":"ℝ≥0","R>=0":"ℝ≥0","nnreal":"ℝ≥0","ennreal":"ℝ≥0∞","enat":"ℕ∞","Zsqrt":"ℤ√","zsqrtd":"ℤ√","liel":"⁅","bracketl":"⁅","lier":"⁆","[-":"⁅","-]":"⁆","lsimplex":"⦋","rsimplex":"⦌","bracketr":"⁆","nhds":"𝓝","nbhds":"𝓝","X":"⨯","vectorproduct":"⨯","crossproduct":"⨯","xs":"×ˢ","coprod":"⨿","sigmaobj":"∐","xf":"×ᶠ","exf":"∃ᶠ","Yot":"Ϳ","goal":"⊢","Vdash":"⊩","Vert":"‖","Vvdash":"⊪","tiny":"⧾","miny":"⧿","heq":"≍","r!":"¡"})
  function abbrev(ev) {
    const t = ev.target, area = t.tagName === 'TEXTAREA'
    if (ev.key !== ' ' && ev.key !== 'Tab' && !(ev.key === 'Enter' && area)) return
    const p = t.selectionStart, m = t.selectionStart === t.selectionEnd && t.value.slice(0, p).match(/\\([^\s\\]+)$/)
    if (m && ABBR[m[1]] !== undefined) {
      t.setSelectionRange(p - m[0].length, p)
      const v = ABBR[m[1]], c = v.indexOf('$CURSOR')
      insert(t, v.replace('$CURSOR', '') + (c < 0 ? (ev.key === ' ' ? ' ' : ev.key === 'Enter' ? '\n' : '') : ''))
      if (c >= 0) { const to = p - m[0].length + c; t.setSelectionRange(to, to) }
      ev.preventDefault(); return
    }
    if (ev.key === 'Tab' && area && !ev.shiftKey) { ev.preventDefault(); insert(t, '  ') }
  }
  function insert(t, s) {   // (with the browser's undo, where it has one)
    if (!document.execCommand || !document.execCommand('insertText', false, s)) {
      t.setRangeText(s, t.selectionStart, t.selectionEnd, 'end'); t.dispatchEvent(new Event('input'))
    }
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', ready); else ready()
  function ready() { if (!window.Reveal) return; if (Reveal.isReady()) start(); else Reveal.on('ready', start) }
})()
