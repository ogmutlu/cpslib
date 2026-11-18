"use strict";
const traces = JSON.parse(document.getElementById("trace-data").textContent);
const $ = id => document.getElementById(id);
const chart = $("chart");
const initialIndex = 0;
let active = traces[initialIndex], time = 0, playing = false, lastTick = null, activeRow = null;
let frameId = null;
let drawing = false, pending = null;
const advisoryLabel = a => `${a.direction} / ${a.target}${a.upper === undefined ? "" : " / " + a.upper}`;
const fmt = n => Number(n.toPrecision(7)).toString();

// Horner evaluation: ascending coefficients, arbitrary finite degree.
function polynomial(coefficients, t) {
  return coefficients.reduceRight((value, c) => value * t + c, 0);
}

// Only the exported data grammar is interpreted. No generated JavaScript or eval.
function numericExpression(node, state) {
  const [op, a, b, c, d] = node;
  if (op === "if_lt") {
    const left=numericExpression(a,state), right=numericExpression(b,state);
    const yes=numericExpression(c,state), no=numericExpression(d,state);
    return () => left() < right() ? yes() : no();
  }
  if (op === "const") return () => a;
  if (op === "var") return () => state[a];
  const left = numericExpression(a, state), right = numericExpression(b, state);
  switch (op) {
    case "add": return () => left() + right();
    case "sub": return () => left() - right();
    case "mul": return () => left() * right();
    case "div": return () => { const d=right(); return d === 0 ? 0 : left()/d; };
    case "min": return () => Math.min(left(), right());
    case "max": return () => Math.max(left(), right());
    default: throw new Error(`Unknown arithmetic operator: ${op}`);
  }
}
function predicateExpression(node, state) {
  const [op, a, b] = node;
  if (op === "true") return () => true;
  if (op === "lt" || op === "le") {
    const left = numericExpression(a, state), right = numericExpression(b, state);
    return op === "lt" ? () => left() < right() : () => left() <= right();
  }
  const left = predicateExpression(a, state), right = predicateExpression(b, state);
  switch (op) {
    case "and": return () => left() && right();
    case "or": return () => left() || right();
    case "implies": return () => !left() || right();
    default: throw new Error(`Unknown predicate operator: ${op}`);
  }
}

// The last segment whose start is <= t: right-continuous controls at boundaries.
function stateAt(trace, t) {
  if (!trace.segments.length) return {...trace.initial, a: 0,
    t: trace.final_clock ?? trace.initial_clock, advisory: trace.final_advisory ?? trace.initial_advisory,
    region: trace.final_lo_safe ?? trace.initial_lo_safe, index: -1};
  let lo = 0, hi = trace.segments.length;
  while (lo < hi) {
    const mid = (lo + hi) >>> 1;
    if (trace.segments[mid].start_time <= t) lo = mid + 1; else hi = mid;
  }
  const index = Math.max(0, lo - 1), s = trace.segments[index];
  const tau = Math.max(0, Math.min(s.duration, t - s.start_time));
  const state = Object.fromEntries(Object.entries(s.polynomials).map(
    ([key, coefficients]) => [key, polynomial(coefficients, tau)]));
  const final = t === trace.duration && trace.model === "safeable";
  return {...state, t:final ? trace.final_clock : state.t, a:s.acceleration,
    advisory:final ? trace.final_advisory : s.advisory,
    region:final ? trace.final_lo_safe : s.lo_safe, index};
}

const regionLayer = document.createElement("canvas");
let regionCache = null, regionTest = null, regionEnvironment = {r:0, h:0, v:0, t:0};
function drawRegion(s) {
  const canvas = $("lo-safe"), ctx = canvas.getContext("2d");
  const {r:[rl, rr], h:[hl, hr]} = active.region_bounds;
  const left = 65, top = 25, width = 900, height = 300;
  const point = (r, h) => [left + (r-rl)/(rr-rl)*width, top + (hr-h)/(hr-hl)*height];
  const cache = [active, s.region, s.v, s.t ?? 0];
  if (!regionCache || cache.some((x,i) => x !== regionCache[i])) {
    if (!regionCache || active !== regionCache[0] || s.region !== regionCache[1]) {
      regionEnvironment = {r:0, h:0, v:s.v, t:s.t ?? 0};
      regionTest = predicateExpression(s.region, regionEnvironment);
    }
    regionEnvironment.v = s.v; regionEnvironment.t = s.t ?? 0;
    regionLayer.width = 180; regionLayer.height = 90;
    const layer = regionLayer.getContext("2d"), pixels = layer.createImageData(180,90);
    for (let y=0; y<90; y++) for (let x=0; x<180; x++) {
      regionEnvironment.r = rl + (x+0.5)/180*(rr-rl);
      regionEnvironment.h = hr - (y+0.5)/90*(hr-hl);
      const safe = regionTest(), i = (y*180+x)*4;
      pixels.data.set(safe ? [184,226,207,255] : [244,239,229,255], i);
    }
    layer.putImageData(pixels,0,0); regionCache = cache;
  }
  ctx.clearRect(0,0,canvas.width,canvas.height);
  ctx.imageSmoothingEnabled = false;
  ctx.drawImage(regionLayer,left,top,width,height);
  ctx.font = "12px system-ui"; ctx.fillStyle = "#52647b";
  ctx.strokeStyle = "#ffffff88"; ctx.lineWidth = 1;
  for (let i=0;i<=5;i++) {
    const r = rl+(rr-rl)*i/5, h = hl+(hr-hl)*i/5;
    const [x,y] = point(r,h);
    ctx.beginPath(); ctx.moveTo(x,top); ctx.lineTo(x,top+height); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(left,y); ctx.lineTo(left+width,y); ctx.stroke();
    ctx.textAlign = "center"; ctx.fillText(fmt(r),x,top+height+22);
    ctx.textAlign = "right"; ctx.fillText(fmt(h),left-8,y+4);
  }
  const p = active.parameters, [bx,by] = point(-p.rp,p.hp), [ex,ey] = point(p.rp,-p.hp);
  ctx.fillStyle = "#ef444433"; ctx.fillRect(bx,by,ex-bx,ey-by);
  ctx.strokeStyle = "#c92121"; ctx.strokeRect(bx,by,ex-bx,ey-by);
  ctx.save(); ctx.beginPath(); ctx.rect(left,top,width,height); ctx.clip();
  ctx.beginPath();
  active.region_path.forEach(([r,h],i) => {const [x,y]=point(r,h); if(i)ctx.lineTo(x,y);else ctx.moveTo(x,y);});
  ctx.strokeStyle = "#33415588"; ctx.lineWidth = 1.5; ctx.stroke();
  const [ox,oy] = point(0,0);
  ctx.beginPath(); ctx.moveTo(ox-8,oy); ctx.lineTo(ox+8,oy);
  ctx.moveTo(ox,oy-8); ctx.lineTo(ox,oy+8);
  ctx.strokeStyle = "#334155"; ctx.lineWidth = 3; ctx.stroke();
  ctx.fillStyle = "#334155"; ctx.textAlign = "left";
  ctx.fillText("Ownship (0, 0)",ox+11,oy+19);
  const [x,y] = point(s.r,s.h);
  ctx.beginPath(); ctx.arc(x,y,6,0,2*Math.PI);
  ctx.fillStyle = "#2563eb"; ctx.fill(); ctx.strokeStyle = "white"; ctx.lineWidth=2;ctx.stroke();
  const labelLeft = x > left+width-140;
  ctx.fillStyle = "#1d4fa8"; ctx.textAlign = labelLeft ? "right" : "left";
  ctx.fillText("Intruder (r, h)",x+(labelLeft ? -11 : 11),y-11);
  ctx.restore();
  ctx.fillStyle="#334155";ctx.textAlign="center";
  ctx.fillText("r · relative horizontal position",left+width/2,top+height+45);
  ctx.save();ctx.translate(16,top+height/2);ctx.rotate(-Math.PI/2);ctx.fillText("h · relative altitude",0,0);ctx.restore();
  $("region-title").textContent = active.model === "safeable"
    ? "Safeable region · current advisory and clock" : active.verification.bounds_satisfied === false
    ? "Lexpl region · bounds not satisfied" : "LoSafe region · current velocity and advisory";
  $("region-status").textContent = `v = ${fmt(s.v)} · ${s.advisory.direction} / ${fmt(s.advisory.target)}`
    + (active.model === "safeable" ? ` · clock ${fmt(s.t)} / ${fmt(active.parameters.horizon)}` : "")
    + (active.verification.bounds_satisfied === false ? " · BoundsQ failed" : "");
}

function scenePoint(x, y) {
  const [xl, xr] = active.scene.x_range, [yb, yt] = active.scene.y_range;
  return [70 + (x - xl) / (xr - xl) * 960, 340 - (y - yb) / (yt - yb) * 290];
}
function setupScene() {
  const ns = "http://www.w3.org/2000/svg", grid = $("sky-grid");
  grid.replaceChildren();
  const [xl, xr] = active.scene.x_range, [yb, yt] = active.scene.y_range;
  for (let i = 0; i <= 5; i++) {
    const x = xl + (xr - xl) * i / 5, y = yb + (yt - yb) * i / 5;
    const [px, py] = scenePoint(x, y);
    for (const attrs of [{x1:px, x2:px, y1:50, y2:340}, {x1:70, x2:1030, y1:py, y2:py}]) {
      const line = document.createElementNS(ns, "line");
      for (const [k, v] of Object.entries(attrs)) line.setAttribute(k, v);
      grid.appendChild(line);
    }
    for (const [tx, ty, value] of [[px, 362, x], [48, py + 4, y]]) {
      const label = document.createElementNS(ns, "text");
      label.setAttribute("x", tx); label.setAttribute("y", ty); label.setAttribute("text-anchor", "middle");
      label.textContent = fmt(value); grid.appendChild(label);
    }
  }
  for (const [id, path] of [["own-trail", active.scene.own_path], ["intruder-trail", active.scene.intruder_path]]) {
    $(id).setAttribute("points", path.map(([x,y]) => scenePoint(x,y).join(",")).join(" "));
  }
  const level = scenePoint(0, 0)[1];
  $("level-line").setAttribute("y1", level); $("level-line").setAttribute("y2", level);
  $("configuration").replaceChildren();
  for (const [label, value] of [["Initial r", active.initial.r], ["Initial h", active.initial.h],
      ["Initial v", active.initial.v], ["Closing speed", active.parameters.rv],
      ["Initial advisory", `${active.initial_advisory.direction} / ${fmt(active.initial_advisory.target)}`]]) {
    const item = document.createElement("span"); item.textContent = `${label}: ${value}`;
    $("configuration").appendChild(item);
  }
}
function drawAircraft(s, t, margin) {
  const ownX = -s.r / 2;
  const intruderX = -ownX;
  const [ox, oy] = scenePoint(ownX, -s.h), [ix, iy] = scenePoint(intruderX, 0);
  $("ownship").setAttribute("transform", `translate(${ox} ${oy})`);
  $("intruder").setAttribute("transform", `translate(${ix} ${iy})`);
  $("ownship").dataset.x = ownX; $("ownship").dataset.altitude = -s.h;
  $("intruder").dataset.x = intruderX; $("intruder").dataset.altitude = 0;
  const pitch = Math.max(-20, Math.min(20, -Math.atan2(s.v, Math.max(Math.abs(active.parameters.rv) / 2, 0.1)) * 180 / Math.PI * (active.parameters.rv < 0 ? -1 : 1)));
  $("ownship-attitude").setAttribute("transform", `rotate(${pitch})`);
  for (const [id, x, y] of [["own-puck", ownX, -s.h], ["intruder-puck", intruderX, 0]]) {
    const [left, top] = scenePoint(x - active.parameters.rp / 2, y + active.parameters.hp / 2);
    const [right, bottom] = scenePoint(x + active.parameters.rp / 2, y - active.parameters.hp / 2);
    const puck = $(id), width = right - left, height = bottom - top;
    const cap = Math.min(height / 5, width / 8);
    const scale = Math.min(0.8, width / 110, height / 55);
    const icon = $(id === "own-puck" ? "ownship-icon" : "intruder-icon");
    const facing = (id === "own-puck" ? 1 : -1) * (active.parameters.rv < 0 ? -1 : 1);
    icon.setAttribute("transform", `scale(${facing * scale} ${scale})`);
    const body = puck.querySelector(".puck-body");
    for (const [key, value] of Object.entries({x:left, y:top+cap, width, height:Math.max(0,height-2*cap)}))
      body.setAttribute(key, value);
    for (const [cls, cy] of [[".puck-top", top + cap], [".puck-bottom", bottom - cap]]) {
      const ellipse = puck.querySelector(cls);
      for (const [key, value] of Object.entries({cx:(left+right)/2, cy, rx:width/2, ry:cap}))
        ellipse.setAttribute(key, value);
    }
  }
  $("sky").dataset.collision = String(margin <= 0);
  $("sky-title").textContent = `At time ${fmt(t)}: ownship and intruder ${margin > 0 ? "are separated" : "are in the NMAC region"}`;
}
function showVerification() {
  const v = active.verification;
  $("outcome").dataset.outcome = v.outcome;
  $("outcome").setAttribute("role", v.outcome === "safety_violation" ? "alert" : "status");
  const regionName = active.model === "safeable" ? "initial SafeableQ" : "initial LexplQ";
  const missing = [v.bounds_satisfied === false ? "BoundsQ" : null,
    v.initial_region === false ? regionName : null,
    v.clock_satisfied === false ? "initial clock bound" : null].filter(Boolean).join(" and ");
  const descriptions = {
    safe: ["Safety assumptions satisfied", "BoundsQ and initial LexplQ passed; the final endpoint is outside NMAC."],
    counterexample: ["Collision with missing assumptions", `${missing} failed; the exact Q endpoint is in NMAC at t = ${fmt(v.witness_time ?? 0)}.`],
    safety_violation: ["Unexpected safety violation", `BoundsQ and initial LexplQ passed, but the exact endpoint is in NMAC at t = ${fmt(v.witness_time ?? 0)}. This contradicts the expected safety guarantee and needs investigation.`],
    execution: ["Execution only", "Safety is unclassified; at least one initial safety assumption failed."]
  };
  let [label, description] = descriptions[v.outcome];
  if (active.model === "safeable") {
    const checks = `BoundsQ = ${v.bounds_satisfied}; ${regionName} = ${v.initial_region}; clock bound = ${v.clock_satisfied}.`;
    if (v.outcome === "safe") {
      label = v.safety_theorem ? "Final endpoint proved safe" : "Initial checks pass";
      description = v.safety_theorem
        ? "Lean proves the accepted Model 5 run ends outside NMAC. " + checks
        : "The export reports a final endpoint outside NMAC. " + checks;
    } else if (v.outcome === "safety_violation") {
      description = `The export reports an NMAC endpoint at t = ${fmt(v.witness_time)} with all safety assumptions satisfied. ` + checks;
    }
  }
  $("outcome").textContent = label; $("outcome-detail").textContent = description;
  $("proof-description").textContent = description;
  $("witness").hidden = v.witness_time === null;
  $("proof-list").replaceChildren();
  for (const theorem of [v.execution_theorem, v.safety_theorem].filter(Boolean)) {
    const item = document.createElement("li"), code = document.createElement("code");
    code.textContent = theorem; item.appendChild(code); $("proof-list").appendChild(item);
  }
  if (v.bounds_satisfied === false)
    $("proof-description").textContent += " Q-only execution because BoundsQ failed.";
  else if (!v.execution_theorem)
    $("proof-description").textContent += " This export has no execution theorem metadata.";
  if (active.model === "immediate" && v.initial_lexpl !== null)
    $("proof-description").textContent += ` Checks: BoundsQ = ${v.bounds_satisfied}; initial LexplQ = ${v.initial_lexpl}.`;
}

// Coalesce updates while Plotly is painting; the slider can still move at arbitrary times.
async function paint() {
  if (drawing || pending === null) return;
  drawing = true;
  try {
    while (pending !== null) {
      const {trace, t, state, margin} = pending;
      pending = null;
      await Plotly.restyle(chart, {
        x: [[state.r], [t], [t], [t], [t]],
        y: [[state.h], [state.h], [state.v], [state.a], [margin]]
      }, trace.markers);
    }
  } finally { drawing = false; }
}

function setTime(t) {
  if (!Number.isFinite(t)) return;
  time = Math.max(0, Math.min(active.duration, t));
  $("time").value = time;
  $("time-number").value = Number(time.toPrecision(12));
  const s = stateAt(active, time), p = active.parameters;
  const margin = Math.max(Math.abs(s.r) - p.rp, Math.abs(s.h) - p.hp);
  for (const key of ["r", "h", "v", "a"]) $(key).textContent = fmt(s[key]);
  $("advisory").textContent = advisoryLabel(s.advisory);
  $("clock-stat").hidden = active.model !== "safeable";
  $("clock").textContent = active.model === "safeable" ? `${fmt(s.t)} / ${fmt(p.horizon)}` : "—";
  $("segment").textContent = s.index < 0 ? "empty execution" : `${s.index + 1} / ${active.segments.length}`;
  $("separation").textContent = `${margin > 0 ? "Separated" : "NMAC"} · ${fmt(margin)}`;
  $("separation").dataset.safe = String(margin > 0);
  if (activeRow) activeRow.classList.remove("active");
  activeRow = $("segments").children[s.index] || null;
  if (activeRow) activeRow.classList.add("active");
  drawAircraft(s, time, margin);
  drawRegion(s);
  pending = {trace: active, t: time, state: s, margin};
  void paint();
}

function pause() {
  playing = false; lastTick = null;
  if (frameId !== null) cancelAnimationFrame(frameId);
  frameId = null; $("play").textContent = "Play";
}
function tick(now) {
  if (!playing) return;
  if (lastTick !== null) setTime(time + (now - lastTick) / 1000 * Number($("speed").value));
  lastTick = now;
  if (time >= active.duration) pause(); else frameId = requestAnimationFrame(tick);
}

async function selectTrace(index) {
  pause();
  $("scenario").disabled = true;
  active = traces[index];
  setupScene();
  showVerification();
  $("time").max = active.duration;
  $("time-number").max = active.duration;
  $("time").disabled = active.duration === 0;
  $("play").disabled = active.duration === 0;
  $("parameters").textContent = Object.entries(active.parameters).map(([k, v]) => `${k} = ${fmt(v)}`).join("  ·  ")
    + `  ·  duration = ${fmt(active.duration)}`;
  $("segments").replaceChildren();
  for (const [i, s] of active.segments.entries()) {
    const row = document.createElement("tr"), e = s.exact;
    for (const value of [i + 1, e.start, e.duration, e.r, e.h, e.v, e.a,
                         s.advisory.direction, e.target, s.advisory.upper ?? "—",
                         s.polynomials.t?.[0] ?? "—", s.replaced ? "yes" : "no"]) {
      const cell = document.createElement("td"); cell.textContent = value; row.appendChild(cell);
    }
    $("segments").appendChild(row);
  }
  $("round-details").hidden = active.model !== "safeable";
  $("rounds").replaceChildren();
  for (const [i,event] of active.rounds.entries()) {
    const row=document.createElement("tr");
    for(const value of [i+1,event.time,`${event.clock_before} → 0`,advisoryLabel(event.advisory),event.flight_count]) {
      const cell=document.createElement("td");cell.textContent=value;row.appendChild(cell);
    }
    $("rounds").appendChild(row);
  }
  await Plotly.react(chart, active.figure.data, active.figure.layout,
                     {responsive: true, displaylogo: false, scrollZoom: false});
  setTime(0);
  $("scenario").disabled = false;
}

for (const [i, trace] of traces.entries()) {
  const option = document.createElement("option"); option.value = i;
  option.textContent = trace.name.replaceAll("_", " "); $("scenario").appendChild(option);
}
$("scenario").addEventListener("change", e => void selectTrace(Number(e.target.value)));
$("time").addEventListener("input", e => { pause(); setTime(Number(e.target.value)); });
$("time-number").addEventListener("input", e => { pause(); setTime(Number(e.target.value)); });
$("reset").addEventListener("click", () => { pause(); setTime(0); });
$("play").addEventListener("click", () => {
  if (playing) { pause(); return; }
  if (time >= active.duration) setTime(0);
  playing = true; lastTick = null; $("play").textContent = "Pause"; frameId = requestAnimationFrame(tick);
});
$("show-path").addEventListener("change", e => { $("flight-paths").style.display = e.target.checked ? "" : "none"; });
$("witness").addEventListener("click", () => { pause(); setTime(active.verification.witness_time); });
$("diagnostics").addEventListener("toggle", () => { if ($("diagnostics").open) Plotly.Plots.resize(chart); });
$("scenario").value = initialIndex;
void selectTrace(initialIndex);
