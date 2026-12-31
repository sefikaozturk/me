// Keep the photo strip usable without a mouse or a horizontal trackpad.
(() => {
  const strip = document.querySelector(".vibes .roll-strip");
  if (!strip || !strip.children.length) return;
  const roll = strip.closest("details");
  const controls = document.createElement("div");
  controls.className = "roll-controls";
  controls.contentEditable = "false";
  controls.innerHTML = `<span></span>
    <button type="button" aria-label="Previous photo">←</button>
    <button type="button" aria-label="Next photo">→</button>`;
  strip.before(controls);
  const [month, prev, next] = controls.children;
  const end = () => strip.scrollWidth - strip.clientWidth;

  // Only take over vertical scrolling when the strip can move in that direction.
  let remainder = 0;
  function move(event, distance) {
    const x = strip.scrollLeft;
    if (!event.cancelable || !distance || (distance < 0 ? x <= 0.5 : x >= end() - 0.5)) {
      remainder = 0;
      return;
    }
    event.preventDefault();
    const target = Math.max(0, Math.min(end(), x + distance + remainder));
    strip.scrollLeft = target;
    remainder = target - strip.scrollLeft;
  }
  strip.addEventListener("wheel", (event) => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || Math.abs(event.deltaX) >= Math.abs(event.deltaY)) return;
    const unit = event.deltaMode === 1 ? 16 : event.deltaMode === 2 ? strip.clientWidth : 1;
    move(event, event.deltaY * unit);
  }, { passive: false });

  // Leave horizontal swipes and pinch zoom to the browser.
  let touch, vertical;
  strip.addEventListener("touchstart", (event) => {
    vertical = false;
    touch = event.touches.length === 1 ? event.touches[0] : null;
  }, { passive: true });
  strip.addEventListener("touchmove", (event) => {
    if (!touch || event.touches.length !== 1) return;
    const point = event.touches[0];
    const dy = touch.clientY - point.clientY;
    if (!vertical && Math.abs(dy) <= Math.abs(touch.clientX - point.clientX)) {
      touch = null;
      return;
    }
    vertical = true;
    touch = point;
    move(event, dy);
  }, { passive: false });

  function step(direction) {
    const x = strip.scrollLeft;
    const photos = Array.from(strip.children);
    const target = direction > 0
      ? photos.find(p => p.offsetLeft > x + 1)
      : photos.reverse().find(p => p.offsetLeft < x - 1);
    strip.scrollTo({
      left: target ? target.offsetLeft : direction > 0 ? end() : 0,
      behavior: matchMedia("(prefers-reduced-motion: reduce)").matches ? "instant" : "smooth"
    });
  }
  prev.onclick = () => step(-1);
  next.onclick = () => step(1);

  function update() {
    if (!roll.open) return;
    const x = strip.scrollLeft;
    prev.disabled = x <= 0.5;
    next.disabled = x >= end() - 0.5;
    const photo = Array.from(strip.children).find(p => p.offsetLeft + p.offsetWidth / 2 > x);
    const date = photo?.querySelector("img")?.alt.match(/^Photo, (.+)$/)?.[1] || "";
    if (month.textContent !== date) month.textContent = date;
  }
  strip.addEventListener("scroll", update);
  roll.addEventListener("toggle", update);
  new ResizeObserver(update).observe(strip);
  update();
})();
