(() => {
  "use strict";
  const one = (selector) => document.querySelector(selector);
  const all = (selector) => Array.from(document.querySelectorAll(selector));
  const rows = all(".witnesses tbody tr");
  const buttons = all(".picker [data-pair]");
  const pairs = rows.map(row => [Number(row.dataset.x), Number(row.dataset.y)]);
  const shapes = Array.from(one("#shapes").children);
  const baseIndex = buttons.findIndex(b => b.getAttribute("aria-pressed") === "true");
  const base = pairs[baseIndex];
  const label = [one("#x-label"), one("#y-label")];
  const fmt = new Intl.NumberFormat("en-US");

  // Scale the drawing by side length. The exact mathematical result is in ExactCount.lean.
  function show(index) {
    const pair = pairs[index];
    pair.forEach((length, i) => {
      const factor = length / base[i];
      const origin = shapes[i].dataset.origin;
      const height = 145 + 108 * length / Math.cbrt(Number(one("#number").textContent.replaceAll(",", "")));
      shapes[i].setAttribute("transform", "translate(" + origin + " " + height + ") scale(" + factor + ")");
      label[i].textContent = fmt.format(length) + "³";
    });
    one("#pair-intro").textContent = "Pair " + (index + 1) + " of 7. ";
    buttons.forEach((button,i) => button.setAttribute("aria-pressed", String(i === index)));
  }
  if (shapes.length === 2 && buttons.length === pairs.length && base) {
    shapes.forEach((g, i) => g.dataset.origin = String(i === 0 ? 113 : 347));
    buttons.forEach((button, i) => {
      button.addEventListener("click", () => show(i));
      button.addEventListener("keydown", event => {
        const n = buttons.length;
        const next = {ArrowRight: (i + 1) % n, ArrowLeft: (i + n - 1) % n, Home: 0, End: n - 1}[event.key];
        if (typeof next === "number") {
          event.preventDefault();
          buttons[next].focus();
          show(next);
        }
      });
    });
    one(".picker").hidden = false;
  }

  const copy = one("#copy");
  if (copy && navigator.clipboard && window.isSecureContext) {
    copy.hidden = false;
    let clear;
    copy.addEventListener("click", async () => {
      try {
        await navigator.clipboard.writeText(one("#cmd").textContent);
        copy.textContent = "Copied";
        one("#copy-status").textContent = "Command copied.";
      } catch {
        const selection = window.getSelection();
        selection.removeAllRanges();
        const range = document.createRange();
        range.selectNodeContents(one("#cmd"));
        selection.addRange(range);
        one("#copy-status").textContent = "Command selected. Use the copy command on your device.";
      }
      clearTimeout(clear);
      clear = setTimeout(() => { copy.textContent = "Copy"; one("#copy-status").textContent = ""; }, 2200);
    });
  }

  const links = all("#toc a");
  const sections = links.map(a => document.getElementById(a.hash.slice(1)));
  let prev = -1;
  function track() {
    let current = -1;
    sections.forEach((section, i) => {
      if (section.getBoundingClientRect().top <= window.innerHeight * .28) current = i;
    });
    if (window.scrollY + window.innerHeight >= document.documentElement.scrollHeight - 4) current = sections.length - 1;
    if (current === prev) return;
    links.forEach((a,i) => {
      if (current === i) a.setAttribute("aria-current", "location");
      else a.removeAttribute("aria-current");
    });
    prev = current;
  }
  let scheduled = false;
  function queue() {
    if (scheduled) return;
    scheduled = true;
    requestAnimationFrame(() => { track(); scheduled = false; });
  }
  window.addEventListener("scroll", queue, {passive: true});
  window.addEventListener("resize", queue);
  document.addEventListener("toggle", queue, true);
  track();
})();
