import CPSLib.Stdlib.ModelFacts
import CPSLib.Tactic.OdeDeriv

/-!
# A car that reacts to several events

- `Crossing.crossing`, a `SimpleEventTriggeredModel` with two events: a car that reacts to a stop
  line and to a speed limit, with its safety proof (`Crossing.crossing_safe`), one obligation per
  event.
- `Road.road`, an `EventTriggeredModel`: the same car on a road with three surfaces and a stop
  line. Its two events have different regions. The file shows how the evolution domains come
  from the regions of the events.
-/

noncomputable section

namespace CPSLib

/-! ## Two events that interact: a car, a stop line and a speed limit

A car drives towards a stop line at `L` on a road with the speed limit `V`. It reacts to two
events: its stopping point reaches the line, and its speed reaches the limit. The boundary of the
first is a parabola in position and speed, the boundary of the second a line, and they cross, so
the state space has four cells. The model names the two events; the safety argument has one
obligation for each, and neither mentions the other. -/

namespace Crossing

/-- A car moving forward: position and speed, `x' = v`, `v' = a`. -/
def car : Plant (K := Unit) (S := ℝ × ℝ) (C := ℝ) (D := (ℝ × ℝ) → (ℝ × ℝ)) where
  dynamics _ a := fun (_, v) => (v, a)
  domain _ := fun (_, v) => 0 ≤ v

/-- What the car reacts to. -/
inductive Event | stopLine | speedLimit
  deriving Inhabited

/-- Braking with `B` from now on, the car stops at or before the line `L`. -/
def CanStop (B L : ℝ) : ℝ × ℝ → Prop
  | (x, v) => x + v ^ 2 / (2 * B) ≤ L

/-- The car is within the speed limit `V`. -/
def WithinLimit (V : ℝ) : ℝ × ℝ → Prop
  | (_, v) => v ≤ V

/-- The car has not passed the line `L`. -/
def BeforeLine (L : ℝ) : ℝ × ℝ → Prop
  | (x, _) => x ≤ L

/-- Brake once the stopping point is at the line. At the speed limit, do not accelerate.
Otherwise choose any acceleration the car has. -/
def driver (A B L V : ℝ) : ℝ × ℝ → SetM ℝ
  | (x, v) => do
    if L ≤ x + v ^ 2 / (2 * B) then
      return -B
    else if V ≤ v then
      chooseFrom {a : ℝ | -B ≤ a ∧ a ≤ 0}
    else
      chooseFrom {a : ℝ | -B ≤ a ∧ a ≤ A}

/-- The car that is asked at the stop-line event and at the speed-limit event. Closedness and
coverage are proved by the defaults. -/
def crossing (A B L V : ℝ) (hA : 0 ≤ A) (hB : 0 < B) :
    SimpleEventTriggeredModel car Event where
  events
    | .stopLine => fun _ => CanStop B L
    | .speedLimit => fun _ => WithinLimit V
  controller _ _ s _ := driver A B L V s

/-- What the driver decides. -/
theorem mem_driver {A B L V x v a : ℝ} :
    a ∈ SetM.run (driver A B L V (x, v)) ↔
      if L ≤ x + v ^ 2 / (2 * B) then a = -B
      else if V ≤ v then -B ≤ a ∧ a ≤ 0
      else -B ≤ a ∧ a ≤ A := by
  simp only [driver]
  split_ifs <;> simp

/-- Beyond the stop-line event the stopping point is at or past the line. -/
theorem stopLine_outside {B L x v : ℝ} (h : (x, v) ∈ closure {s | ¬ CanStop B L s}) :
    L ≤ x + v ^ 2 / (2 * B) := by
  have hClosed : IsClosed {s : ℝ × ℝ | L ≤ s.1 + s.2 ^ 2 / (2 * B)} :=
    isClosed_le continuous_const (by fun_prop)
  exact closure_minimal (fun s hs => (not_le.mp hs).le) hClosed h

/-- Beyond the speed-limit event the speed is at or above the limit. -/
theorem speedLimit_outside {V x v : ℝ} (h : (x, v) ∈ closure {s | ¬ WithinLimit V s}) :
    V ≤ v := by
  have hClosed : IsClosed {s : ℝ × ℝ | V ≤ s.2} := isClosed_le continuous_const (by fun_prop)
  exact closure_minimal (fun s hs => (not_le.mp hs).le) hClosed h

/-- The obligation of the stop line: braking keeps the stopping point where it is. -/
theorem brake_keeps_stopLine (A B L V : ℝ) (hA : 0 ≤ A) (hB : 0 < B) {x v : ℝ}
    (hStop : CanStop B L (x, v)) :
    (crossing A B L V hA hB).KeepsRegion .stopLine () (-B) (x, v) := by
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  have h := dIle (σ := ℝ × ℝ) (ode := car.dynamics () (-B))
    (domain := fun s => (crossing A B L V hA hB).beyond .stopLine () s ∧ car.domain () s)
    (pre := fun s => s = (x, v))
    (fun (x', v') => x' + v' ^ 2 / (2 * B) - L) (fun _ => 0)
    (by ode_deriv [car, divAsMul]; field_simp; ring)
    (by rintro s rfl; exact sub_nonpos.mpr hStop)
    (fun _ _ => le_rfl)
  rintro s hs ⟨x', v'⟩ hs'
  exact sub_nonpos.mp (h s hs _ hs')

/-- The obligation of the speed limit: without accelerating, the speed does not rise. -/
theorem coast_keeps_speedLimit (A B L V : ℝ) (hA : 0 ≤ A) (hB : 0 < B) {a x v : ℝ}
    (ha : a ≤ 0) (hLimit : WithinLimit V (x, v)) :
    (crossing A B L V hA hB).KeepsRegion .speedLimit () a (x, v) := by
  have h := dIle (σ := ℝ × ℝ) (ode := car.dynamics () a)
    (domain := fun s => (crossing A B L V hA hB).beyond .speedLimit () s ∧ car.domain () s)
    (pre := fun s => s = (x, v))
    (fun (_, v') => v' - V) (fun _ => a)
    (by ode_deriv [car])
    (by rintro s rfl; exact sub_nonpos.mpr hLimit)
    (fun _ _ => ha)
  rintro s hs ⟨x', v'⟩ hs'
  exact sub_nonpos.mp (h s hs _ hs')

/-- The safety argument: one obligation per event. Strictly inside the region of an event there is
nothing to show for it. -/
theorem crossing_safety (A B L V : ℝ) (hA : 0 ≤ A) (hB : 0 < B) :
    (crossing A B L V hA hB).Safety where
  controller := by
    rintro ⟨⟩ _ ⟨x, v⟩ _ hInside a ha e
    have ha := mem_driver.mp ha
    cases e
    · by_cases hAt : L ≤ x + v ^ 2 / (2 * B)
      · simp only [hAt, ↓reduceIte] at ha
        subst ha
        exact brake_keeps_stopLine A B L V hA hB (hInside .stopLine)
      · exact (crossing A B L V hA hB).keepsRegion_of_inside .stopLine () a (x, v)
          fun hOutside => hAt (stopLine_outside hOutside)
    · by_cases hAt : V ≤ v
      · refine coast_keeps_speedLimit A B L V hA hB ?_ (hInside .speedLimit)
        split_ifs at ha
        · rw [ha]; linarith
        · exact ha.2
      · exact (crossing A B L V hA hB).keepsRegion_of_inside .speedLimit () a (x, v)
          fun hOutside => hAt (speedLimit_outside hOutside)

/-- A car that can stop before the line and is within the speed limit never passes the line and
never exceeds the limit. -/
theorem crossing_safe (A B L V : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (c : Config Unit ℝ (ℝ × ℝ))
    (hStop : CanStop B L c.state) (hLimit : WithinLimit V c.state) :
    ∀ y ∈ SetM.run ((crossing A B L V hA hB).program c),
      BeforeLine L y.state ∧ WithinLimit V y.state := by
  intro y hy
  have hInside := (crossing_safety A B L V hA hB).ensures c
    (fun e => by cases e <;> assumption) y hy
  refine ⟨?_, hInside .speedLimit⟩
  have hStop' : CanStop B L y.state := hInside .stopLine
  rcases hState : y.state with ⟨x, v⟩
  rw [hState] at hStop'
  have hBraking : 0 ≤ v ^ 2 / (2 * B) := by positivity
  dsimp only [CanStop, BeforeLine] at hStop' ⊢
  linarith

end Crossing

/-! ## Two events with different regions: surfaces and a stop line

The car of `Crossing` on a road whose surface changes with the position. A flow ends at the
latest when the car reaches a new surface or when its stopping point reaches the line. The two
events have different regions: three surfaces, and the two sides of the stop-line boundary.

How a flow gets its evolution domain:
1. `inRegion` is a table: for every event, where each of its regions holds.
2. A cycle chooses one region of every event, `regionOf : (e : Event) → Region e`.
3. Its evolution domain is the conjunction of the chosen regions and the plant's domain.

Nothing is enumerated ahead of time: there is one `evolve`, and the choice is plugged into its
domain. A choice whose domain fails at the start has no flow, so away from the boundaries the
state decides. -/

namespace Road

open Crossing (car)

/-- The surface of the road, by position. -/
inductive Surface | asphalt | gravel | ice

/-- Whether the car can still stop before the line. -/
inductive Stopping | canStop | mustBrake

/-- What the car reacts to: a new surface, and its stopping point reaching the line. -/
inductive Event | surface | stopLine
  deriving Inhabited

/-- The regions of each event. -/
abbrev Region : Event → Type
  | .surface => Surface
  | .stopLine => Stopping

/-- The table of regions: where region `i` of event `e` holds. -/
def inRegion (B L : ℝ) : (e : Event) → Region e → ℝ × ℝ → Prop
  | .surface, .asphalt => fun (x, _) => x ≤ 100
  | .surface, .gravel => fun (x, _) => 100 ≤ x ∧ x ≤ 200
  | .surface, .ice => fun (x, _) => 200 ≤ x
  | .stopLine, .canStop => fun (x, v) => x + v ^ 2 / (2 * B) ≤ L
  | .stopLine, .mustBrake => fun (x, v) => L ≤ x + v ^ 2 / (2 * B)

/-- Brake once the stopping point is at the line. Otherwise accelerate as much as the surface
allows. -/
def driver (A B L : ℝ) : ℝ × ℝ → SetM ℝ
  | (x, v) => do
    if L ≤ x + v ^ 2 / (2 * B) then
      return -B
    else if x ≤ 100 then
      chooseFrom {a : ℝ | -B ≤ a ∧ a ≤ A}
    else if x ≤ 200 then
      chooseFrom {a : ℝ | -B ≤ a ∧ a ≤ A / 2}
    else
      chooseFrom {a : ℝ | -B ≤ a ∧ a ≤ A / 4}

/-- The car that is asked at every new surface and when its stopping point reaches the line.
Closedness of the five regions is proved by the default; coverage is one case per event. -/
def road (A B L : ℝ) (hA : 0 ≤ A) (hB : 0 < B) : EventTriggeredModel car Region where
  regions e i _ := inRegion B L e i
  controller _ _ s _ := driver A B L s
  covers_whole e _ := fun (x, v) _ => by
    cases e
    · by_cases hAsphalt : x ≤ 100
      · exact ⟨.asphalt, hAsphalt⟩
      by_cases hGravel : x ≤ 200
      · exact ⟨.gravel, (not_le.mp hAsphalt).le, hGravel⟩
      · exact ⟨.ice, (not_le.mp hGravel).le⟩
    · exact (le_total (x + v ^ 2 / (2 * B)) L).elim (⟨.canStop, ·⟩) (⟨.mustBrake, ·⟩)

/-- Whatever the driver decides in the domain, its flow can start. -/
example (A B L : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (a x v : ℝ) (hv : 0 ≤ v) :
    (SetM.run ((road A B L hA hB).flow () a (x, v))).Nonempty :=
  ((road A B L hA hB).flow_nonempty_iff () a (x, v)).mpr hv

/-! ### Inspecting the evolution domains -/

/-- A choice of one region of every event. -/
def cell (surface : Surface) (stopping : Stopping) : (e : Event) → Region e
  | .surface => surface
  | .stopLine => stopping

/-- Something holds for every event iff it holds for each of the two. -/
theorem Event.forall {P : Event → Prop} : (∀ e, P e) ↔ P .surface ∧ P .stopLine :=
  ⟨fun h => ⟨h _, h _⟩, fun h e => by cases e; exacts [h.1, h.2]⟩

section

variable (A B L : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (a x v sinceDecision : ℝ)

-- On gravel, able to stop. Change the cell and Lean reports the new evolution domain.
/-- info: ((100 ≤ x ∧ x ≤ 200) ∧ x + v ^ 2 / (2 * B) ≤ L) ∧ 0 ≤ v -/
#guard_msgs in
#simp [road, Event.forall, car, cell, inRegion]
  (road A B L hA hB).constraints (cell .gravel .canStop) () a (x, v) sinceDecision ∧
    car.domain () (x, v)

-- On ice, at or past the point where it has to brake.
/-- info: (200 ≤ x ∧ L ≤ x + v ^ 2 / (2 * B)) ∧ 0 ≤ v -/
#guard_msgs in
#simp [road, Event.forall, car, cell, inRegion]
  (road A B L hA hB).constraints (cell .ice .mustBrake) () a (x, v) sinceDecision ∧
    car.domain () (x, v)

end

/-- The flow of `road` with the choice written out: choosing a region of every event is choosing
a surface and a side of the stop line. -/
theorem road_flow (A B L : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (a : ℝ) (s : ℝ × ℝ) :
    (road A B L hA hB).flow () a s = (do
      let surface ← choose Surface
      let stopping ← choose Stopping
      evolve (car.dynamics () a, timeODE)
        (fun (s, _) =>
          (inRegion B L .surface surface s ∧ inRegion B L .stopLine stopping s) ∧
            car.domain () s)
        (s, 0)) := by
  refine Set.ext fun p => ?_
  change p ∈ SetM.run ((road A B L hA hB).flow () a s) ↔ p ∈ SetM.run (_ >>= _)
  rw [EventTriggeredModel.flow_def]
  simp only [mem_run_bind, mem_run_choose, true_and]
  constructor
  · rintro ⟨regionOf, h⟩
    exact ⟨regionOf .surface, regionOf .stopLine, mem_evolve_mono _
      (fun _ h => ⟨⟨h.1 .surface, h.1 .stopLine⟩, h.2⟩) h⟩
  · rintro ⟨surface, stopping, h⟩
    exact ⟨cell surface stopping, mem_evolve_mono _
      (fun _ h => ⟨Event.forall.mpr h.1, h.2⟩) h⟩

end Road

end CPSLib
