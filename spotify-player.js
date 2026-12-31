// This file is optional. A blank slot never contacts Spotify.
// Configure only material you can distribute. Keep playback independent of the illustration.
const timeoutMs = 12000
let library

function getAPI() {
  if (library) return library
  library = new Promise((resolve, reject) => {
    const script = document.createElement('script')
    const timer = setTimeout(fail, timeoutMs)
    function fail() {
      clearTimeout(timer)
      script.remove()
      if (window.onSpotifyIframeApiReady === ready) delete window.onSpotifyIframeApiReady
      library = null
      reject(new Error('Spotify API unavailable'))
    }
    function ready(api) {
      if (!api?.createController) return fail()
      clearTimeout(timer)
      script.onerror = null
      resolve(api)
    }
    window.onSpotifyIframeApiReady = ready
    script.async = true
    script.onerror = fail
    script.src = 'https://open.spotify.com/embed/iframe-api/v1'
    document.head.append(script)
  })
  return library
}

// Do not infer an embed from a listening link, user input or URL parameters.
function source(value) {
  if (typeof value !== 'string') return null
  try {
    const url = new URL(value)
    if (url.origin !== 'https://open.spotify.com' || url.username || url.password) return null
    const parts = url.pathname.match(/^\/(?:intl-[a-z-]+\/)?(track|episode)\/([a-zA-Z0-9]{22})\/?$/)
    return parts ? 'spotify:' + parts[1] + ':' + parts[2] : null
  } catch {
    return null
  }
}

export async function install(room) {
  const response = await fetch(new URL('./spotify-sources.json', import.meta.url))
  if (!response.ok) throw new Error('No player configuration')
  const slots = await response.json()
  if (!Object.values(slots).some(source)) return () => {}

  const panel = document.createElement('div')
  panel.id = 'spotify-slot'
  panel.hidden = true
  panel.innerHTML = `
    <div class="embed-mount"></div>
    <div role="status"></div>
    <button type="button" hidden>Try again</button>
    <small>Spotify may use cookies. <a href="https://www.spotify.com/legal/privacy-policy/" target="_blank" rel="noopener noreferrer">Privacy policy ↗</a></small>`
  room.querySelector('#tools').before(panel)
  const retry = panel.querySelector('button')
  const section = room.closest('details')
  const status = panel.querySelector('[role=status]')
  const mount = panel.querySelector('.embed-mount')
  let active, controller, timer, version = 0, ready = false

  function reset() {
    version++
    clearTimeout(timer)
    ready = false
    try { controller?.destroy() } catch { /* already detached */ }
    controller = null
    mount.replaceChildren()
    status.textContent = ''
    retry.hidden = true
  }

  async function load() {
    if (!active || section?.open === false) return
    const request = ++version
    retry.hidden = true
    status.textContent = 'Loading Spotify…'
    function fallback() {
      if (request !== version) return
      reset()
      status.textContent = 'The player couldn’t load. You can use the Spotify link below.'
      retry.hidden = false
    }
    try {
      const api = await getAPI()
      if (request !== version) return
      const target = document.createElement('div')
      mount.replaceChildren(target)
      timer = setTimeout(fallback, timeoutMs)
      api.createController(target, { uri: active, width: '100%', height: 80 }, player => {
        if (request !== version) { player.destroy(); return }
        controller = player
        player.addListener('ready', () => {
          if (request !== version) return
          clearTimeout(timer)
          status.textContent = ''
          ready = true
        })
      })
    } catch { fallback() }
  }

  retry.onclick = load
  section?.addEventListener('toggle', () => {
    reset()
    if (section.open) load()
  })
  return number => {
    const next = source(slots[number])
    if (active === next) return
    active = next
    panel.hidden = !active
    if (active && ready && typeof controller?.loadEntity === 'function') {
      try {
        const result = controller.loadEntity(active)
        const id = ++version
        result?.catch?.(() => {
          if (id !== version) return
          reset()
          load()
        })
        return
      } catch { /* Recreate if switching isn't supported. */ }
    }
    reset()
    load()
  }
}
