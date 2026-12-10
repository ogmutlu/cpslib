import CPSLib.Examples.FM11.Structured.Challenge

/-!
# Highway Car Control Case Study (FM11): sanity claims of the hybrid models

The `Verified` claims of `Structured/Challenge.lean` say that runs from a safe lane stay safe.
They would also hold for a controller that only lets cars brake, or for one whose test never
matters. The claims here rule both out, for each of the four models:
- `CanReach`, accelerating: whenever on a run a car passes FM11's response-time test `Safe_ε`
  behind its leader (`PassesSafe`, `MayAccelerate`), it can accelerate with any `a` in `[-B, A]`.
- `CanReach`, staying stopped: whenever on a run a car is stopped, it can stay stopped.
- `ControllerNeeded`: the test `Safe_ε` is needed. Without it (`llcUnchecked`,
  `laneUnchecked`, `ghcController` with a guard that always passes), a car that keeps its speed
  behind a stopped leader comes too close to it.

Each claim makes the assumptions of the model's `Verified` claim. The claims about one car of a
fixed lane (Model 2) and the test claim of Model 2 assume that the lane holds at least two cars,
so that a car can have a leader.
-/

open CPSLib

namespace FM11.Structured

noncomputable section

/-! ## Specifications -/

/-- The follower `f` passes FM11's response-time test `Safe_ε` behind the leader `l`: the guard of
accelerating in local lane control. -/
def PassesSafe (A b B ε : ℝ) (f l : Car) : OdeSt → Prop
  | (x, v) => Safe_ε A b B ε x v f l

/-- Car `i` has a leader among `cars` behind which it passes `Safe_ε`: the guard of accelerating
in a lane. -/
def MayAccelerate (A b B ε : ℝ) (cars : Finset Car) (i : Car) : OdeSt → Prop
  | (x, v) => ∃ l, l.IsLeaderOf i cars x ∧ Safe_ε A b B ε x v i l

/-- Car `i` is on the highway, and in every lane it occupies it may accelerate: the guard of
accelerating on the highway. -/
def MayAccelerateEverywhere (A b B ε : ℝ) (lanes : Finset Lane) (i : Car) :
    Config (Lane → Finset Car) Accel OdeSt → Prop
  | ⟨cars, _, s, _⟩ =>
    i ∈ lanes.biUnion cars ∧ ∀ l ∈ lanes, i ∈ cars l → MayAccelerate A b B ε (cars l) i s

/-- Car `i` is stopped. -/
def Stopped (i : Car) : OdeSt → Prop
  | (_, v) => v i = 0

/-! ## Controllers without the test -/

/-- The follower's controller without the response-time test: brake, accelerate within `[-B, A]`
at any distance, or stay stopped. -/
def f_unchecked (A b B : ℝ) (f : Car) (v a : Car → ℝ) : SetM (Car → ℝ) :=
  (do
    let af ← choose ℝ
    unless (-B ≤ af ∧ af ≤ -b) do abort
    return Function.update a f af)
    <|>
  (do
    let af ← choose ℝ
    unless (-B ≤ af ∧ af ≤ A) do abort
    return Function.update a f af)
    <|>
  (do
    unless v f = 0 do abort
    return Function.update a f 0)

/-- Local lane control without the response-time test. -/
def llcUnchecked (A b B : ℝ) (f l : Car) : Controller Unit OdeSt Accel :=
  fun _ a (_, v) _ => do
    let a ← l_ctrl A B l a
    f_unchecked A b B f v a

/-- The controller of a lane without the response-time test: a car may accelerate behind any
leader. -/
def laneUnchecked (A b B : ℝ) (cars : Finset Car) (x v : Car → ℝ) : SetM Accel := do
  let mut a : Accel := fun _ => 0
  for i in cars.toList do
    let ai ← ctrlCar A b B (fun _ _ _ _ => True) cars i x v
    a := Function.update a i ai
  return a

/-! ## Model 1: local lane control -/

/-- Whenever on a run the follower passes `Safe_ε`, it can accelerate with `af`. -/
theorem llc_canReach_accelerate (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b)
    (hbB : b ≤ B) {f l : Car} (hfl : f ≠ l) (af : ℝ) (haf : -B ≤ af ∧ af ≤ A) :
    (llc A b B ε hA hb hbB f l).CanReach
      (pre := fun x => Following b B f l x.state)
      (condition := fun x => PassesSafe A b B ε f l x.state)
      (goal := fun x => x.command f = af) := sorry

/-- Whenever on a run the follower is stopped, it can stay stopped. -/
theorem llc_canReach_stay (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    (llc A b B ε hA hb hbB f l).CanReach
      (pre := fun x => Following b B f l x.state)
      (condition := fun x => Stopped f x.state)
      (goal := fun x => x.command f = 0) := sorry

/-- Without `Safe_ε`, the follower can come too close to the leader. -/
theorem llc_testNeeded (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    (llc A b B ε hA hb hbB f l).ControllerNeeded
      (pre := fun x => Following b B f l x.state)
      (post := fun x => Following b B f l x.state)
      (relaxed := llcUnchecked A b B f l) := sorry

/-! ## Model 2: global lane control -/

/-- Whenever on a run car `i` of the lane passes `Safe_ε` behind its leader, it can accelerate
with `ai`. -/
theorem glc_canReach_accelerate (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b)
    (hbB : b ≤ B) {cars : Finset Car} (hTwo : 1 < cars.card) {i : Car} (hi : i ∈ cars)
    (ai : ℝ) (hai : -B ≤ ai ∧ ai ≤ A) :
    (glc A b B ε hbB cars).CanReach
      (pre := fun x => SafeLane b B cars x.state)
      (condition := fun x => MayAccelerate A b B ε cars i x.state)
      (goal := fun x => x.command i = ai) := sorry

/-- Whenever on a run car `i` is stopped, it can stay stopped. -/
theorem glc_canReach_stay (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {cars : Finset Car} (hCars : cars.Nonempty) (i : Car) :
    (glc A b B ε hbB cars).CanReach
      (pre := fun x => SafeLane b B cars x.state)
      (condition := fun x => Stopped i x.state)
      (goal := fun x => x.command i = 0) := sorry

/-- Without `Safe_ε`, a car of the lane can come too close to its leader. -/
theorem glc_testNeeded (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {cars : Finset Car} (hTwo : 1 < cars.card) :
    (glc A b B ε hbB cars).ControllerNeeded
      (pre := fun x => SafeLane b B cars x.state)
      (post := fun x => SafeLane b B cars x.state)
      (relaxed := fun _ _ (x, v) _ => laneUnchecked A b B cars x v) := sorry

/-! ## Model 3: local highway control -/

/-- Whenever on a run car `i` of the lane passes `Safe_ε` behind its leader, it can accelerate
with `ai`. -/
theorem lhc_canReach_accelerate (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b)
    (hbB : b ≤ B) (i : Car) (ai : ℝ) (hai : -B ≤ ai ∧ ai ≤ A) :
    (lhc A b B ε hbB).CanReach
      (pre := fun x => SafeLane b B x.context x.state)
      (condition := fun x => MayAccelerate A b B ε x.context i x.state)
      (goal := fun x => x.command i = ai) := sorry

/-- Whenever on a run car `i` is stopped, it can stay stopped. -/
theorem lhc_canReach_stay (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (i : Car) :
    (lhc A b B ε hbB).CanReach
      (pre := fun x => SafeLane b B x.context x.state)
      (condition := fun x => Stopped i x.state)
      (goal := fun x => x.command i = 0) := sorry

/-- Without `Safe_ε`, a car of the lane can come too close to its leader. -/
theorem lhc_testNeeded (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) :
    (lhc A b B ε hbB).ControllerNeeded
      (pre := fun x => SafeLane b B x.context x.state)
      (post := fun x => SafeLane b B x.context x.state)
      (relaxed := fun cars _ (x, v) _ => laneUnchecked A b B cars x v) := sorry

/-! ## Model 4: global highway control -/

/-- Whenever on a run car `i` may accelerate in every lane it occupies, it can accelerate with
`ai`. -/
theorem ghc_canReach_accelerate (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b)
    (hbB : b ≤ B) {lanes : Finset Lane} (hLanes : lanes.Nonempty) (i : Car) (ai : ℝ)
    (hai : -B ≤ ai ∧ ai ≤ A) :
    (ghc A b B ε hbB lanes).CanReach
      (pre := fun x => SafeHighway b B lanes x.context x.state)
      (condition := MayAccelerateEverywhere A b B ε lanes i)
      (goal := fun x => x.command i = ai) := sorry

/-- Whenever on a run car `i` is stopped, it can stay stopped. -/
theorem ghc_canReach_stay (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {lanes : Finset Lane} (hLanes : lanes.Nonempty) (i : Car) :
    (ghc A b B ε hbB lanes).CanReach
      (pre := fun x => SafeHighway b B lanes x.context x.state)
      (condition := fun x => Stopped i x.state)
      (goal := fun x => x.command i = 0) := sorry

/-- Without `Safe_ε`, a car on the highway can come too close to its leader. -/
theorem ghc_testNeeded (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {lanes : Finset Lane} (hLanes : lanes.Nonempty) :
    (ghc A b B ε hbB lanes).ControllerNeeded
      (pre := fun x => SafeHighway b B lanes x.context x.state)
      (post := fun x => SafeHighway b B lanes x.context x.state)
      (relaxed := fun cars _ (x, v) _ =>
        ghcController A b B lanes (fun _ _ _ _ => True) cars x v) := sorry

end

end FM11.Structured
