import CPSLib.Examples.FM11.Structured.Proof

/-!
# Highway Car Control Case Study (FM11): proofs of the sanity claims of the hybrid models

This file imports the proofs of the claims of the hybrid models (`Structured/Proof.lean`), for
their safety arguments and controller lemmas, not a `Challenge.lean`. It proves the three claims
of `Sanity/Challenge.lean` for each of the four models.

- Accelerating (`*_canReach_accelerate`): a run from a safe lane stays safe (`llc_safe`,
  `glc_safety`, `lhc_safety`, `ghc_safe`), so every car drives forward, and a cycle with a flow
  of length `0` takes any command of the controller (`reaches_of_controller`). The controller may
  let the car accelerate with the given value behind the leader where it passes `Safe_ε`
  (`mem_ctrlCar_accelerate`) and brake every other moving car (`accelerateOne`). The condition
  holds at the start of a run: the car stopped far behind every other stopped car
  (`farBehind`), in a lane of at least two cars. Models 3 and 4 choose that lane as `{i, i + 1}`,
  Model 4 in every lane of the highway.
- Staying stopped (`*_canReach_stay`): the same cycle with the command that brakes every moving
  car (`brake_mem_laneController`, `brake_mem_ghcController`), which gives a stopped car `0`. The
  condition holds at the start of a run in a lane of stopped cars, or in an empty one.
- The test is needed (`*_testNeeded`): the controller without the test makes every decision of
  the model's controller (`laneController_subset`, `ghcController_subset`). It also lets a
  follower at `0` with speed `2bε` keep its speed behind a leader stopped at `3bε²`, while every
  other car stays stopped further ahead (`tailgatePos`, `tailgateVel`). At the start the follower
  stops at `2bε²`, before the leader, so the lane is safe (`tailgate_laneSafe`). After a period
  it is at `2bε²`, still behind the leader, and stops only at `4bε²` (`tailgate_not_behind`).
  Models 3 and 4 choose the lane `{0, 1}`, Model 4 in every lane of the highway.
-/

noncomputable section

open CPSLib

namespace FM11.Structured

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

/-! ## What the controllers may command -/

/-- Every run of a loop is a run of a loop whose iterations have more runs. -/
theorem forIn_list_subset {α β : Type} (xs : List α) (init : β)
    {body₁ body₂ : α → β → SetM (ForInStep β)}
    (h : ∀ i r, SetM.run (body₁ i r) ⊆ SetM.run (body₂ i r)) :
    SetM.run (forIn xs init body₁) ⊆ SetM.run (forIn xs init body₂) := by
  induction xs generalizing init with
  | nil => exact subset_rfl
  | cons i xs ih =>
    simp only [List.forIn_cons]
    refine subset_bind (h i init) fun step _ => ?_
    cases step with
    | done r => exact subset_rfl
    | yield r => exact ih r

/-- A weaker guard lets `ctrlCar` choose more. -/
theorem ctrlCar_subset {A b B : ℝ} {guard₁ guard₂ : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop}
    (h : ∀ x v i l, guard₁ x v i l → guard₂ x v i l) (cars : Finset Car) (i : Car)
    (x v : Car → ℝ) :
    SetM.run (ctrlCar A b B guard₁ cars i x v) ⊆ SetM.run (ctrlCar A b B guard₂ cars i x v) := by
  unfold ctrlCar
  exact subset_orElse subset_rfl (subset_orElse (subset_bind subset_rfl fun l _ =>
    subset_bind (subset_ensure (h x v i l)) fun _ _ => subset_rfl) subset_rfl)

/-- The controller of a lane makes only decisions that the controller without the test makes. -/
theorem laneController_subset (A b B ε : ℝ) (cars : Finset Car) (x v : Car → ℝ) :
    SetM.run (laneController A b B ε cars x v) ⊆ SetM.run (laneUnchecked A b B cars x v) := by
  unfold laneController laneUnchecked
  simp only [bind_pure]
  exact forIn_list_subset _ _ fun i _ =>
    subset_bind (ctrlCar_subset (fun _ _ _ _ _ => trivial) cars i x v) fun _ _ => subset_rfl

/-- A weaker guard lets the controller of the highway choose more. -/
theorem ghcController_subset (A b B : ℝ) (lanes : Finset Lane)
    {guard₁ guard₂ : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop}
    (h : ∀ x v i l, guard₁ x v i l → guard₂ x v i l) (cars : Lane → Finset Car)
    (x v : Car → ℝ) :
    SetM.run (ghcController A b B lanes guard₁ cars x v) ⊆
      SetM.run (ghcController A b B lanes guard₂ cars x v) := by
  unfold ghcController
  simp only [bind_pure]
  refine forIn_list_subset _ _ fun i _ => subset_bind subset_rfl fun ai _ =>
    subset_bind (forIn_list_subset _ _ fun l _ => ?_) fun _ _ => subset_rfl
  split_ifs
  · exact subset_bind (subset_ensure (ctrlCar_subset h _ _ _ _ ·)) fun _ _ => subset_rfl
  · exact subset_rfl

/-- A car may accelerate with any `ai` in `[-B, A]` behind a leader that passes the guard. -/
theorem mem_ctrlCar_accelerate {A b B : ℝ}
    {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop} {cars : Finset Car} {i l : Car}
    {x v : Car → ℝ} {ai : ℝ} (hl : l.IsLeaderOf i cars x) (hGuard : guard x v i l)
    (hai : -B ≤ ai ∧ ai ≤ A) :
    ai ∈ SetM.run (ctrlCar A b B guard cars i x v) := by
  setm_mem

/-- A stopped car may stay stopped. -/
theorem zero_mem_ctrlCar {A b B : ℝ}
    {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop} {cars : Finset Car} {i : Car}
    {x v : Car → ℝ} (hv : v i = 0) :
    (0 : ℝ) ∈ SetM.run (ctrlCar A b B guard cars i x v) := by
  setm_mem

/-- A command is one of the controller of a lane when every car of the lane may choose its
component and every other car gets `0`. -/
theorem mem_laneController_of {A b B ε : ℝ} {cars : Finset Car} {x v : Car → ℝ} (a : Accel)
    (hMem : ∀ i ∈ cars, a i ∈ SetM.run (ctrlCar A b B (Safe_ε A b B ε) cars i x v))
    (hFrame : ∀ i, i ∉ cars → a i = 0) :
    a ∈ SetM.run (laneController A b B ε cars x v) := by
  unfold laneController
  simp only [bind_pure]
  exact mem_forIn_update_of _ (Finset.nodup_toList _) _ _
    (fun i hi _ => mem_run_bind_of (hMem i (Finset.mem_toList.mp hi)) (mem_pure_of rfl))
    fun i hi => hFrame i (Finset.mem_toList.not.mp hi)

/-- The same for the controller of a lane without the test. -/
theorem mem_laneUnchecked_of {A b B : ℝ} {cars : Finset Car} {x v : Car → ℝ} (a : Accel)
    (hMem : ∀ i ∈ cars, a i ∈ SetM.run (ctrlCar A b B (fun _ _ _ _ => True) cars i x v))
    (hFrame : ∀ i, i ∉ cars → a i = 0) :
    a ∈ SetM.run (laneUnchecked A b B cars x v) := by
  unfold laneUnchecked
  simp only [bind_pure]
  exact mem_forIn_update_of _ (Finset.nodup_toList _) _ _
    (fun i hi _ => mem_run_bind_of (hMem i (Finset.mem_toList.mp hi)) (mem_pure_of rfl))
    fun i hi => hFrame i (Finset.mem_toList.not.mp hi)

/-- A command is one of the controller of the highway when every active car may choose its
component in every lane it occupies and every other car gets `0`. -/
theorem mem_ghcController_of {A b B : ℝ} {lanes : Finset Lane}
    {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop} {cars : Lane → Finset Car}
    {x v : Car → ℝ} (a : Accel)
    (hMem : ∀ i ∈ lanes.biUnion cars, ∀ l ∈ lanes, i ∈ cars l →
      a i ∈ SetM.run (ctrlCar A b B guard (cars l) i x v))
    (hFrame : ∀ i, i ∉ lanes.biUnion cars → a i = 0) :
    a ∈ SetM.run (ghcController A b B lanes guard cars x v) := by
  unfold ghcController
  simp only [bind_pure]
  refine mem_forIn_update_of _ (Finset.nodup_toList _) _ _ (fun i hi _ => ?_)
    fun i hi => hFrame i (Finset.mem_toList.not.mp hi)
  have hi := Finset.mem_toList.mp hi
  refine mem_run_bind_of (x := a i) mem_choose
    (mem_run_bind_of (mem_forIn_list_self _ _ fun l hl => ?_) (mem_pure_of rfl))
  split_ifs with hil
  · exact mem_run_bind_of (mem_ensure_of (u := ()) (hMem i hi l (Finset.mem_toList.mp hl) hil))
      (mem_pure_of rfl)
  · exact mem_pure_of rfl

/-! ## Cycles of the plants -/

/-- A cycle of a model of `carsPlant` in which the context stays, under any command of the
controller, for a duration `d` of at most one period in which no active car drives backwards. -/
theorem carsPlant_step {K : Type} {active : K → Finset Car}
    (m : SimpleTimeTriggeredModel (carsPlant active)) (hReset : ∀ k c s, m.reset k c s = s)
    (k : K) (u a : Accel) (x v : Car → ℝ) (t d : ℝ)
    (ha : a ∈ SetM.run (m.controller k u (x, v) t)) (hd : 0 ≤ d) (hdε : d ≤ m.period)
    (hForward : ∀ s ∈ Set.Icc 0 d, ∀ i ∈ active k, 0 ≤ v i + a i * s) :
    ⟨k, a, ((fun i => x i + v i * d + a i * d ^ 2 / 2), (fun i => v i + a i * d)), t + d⟩ ∈
      SetM.run (m.step ⟨k, u, (x, v), t⟩) := by
  have hEvol := constantAcceleration_evolution (active k : Set Car) a x v
    ((carsPlant active).domain k) d hForward
  exact m.mem_step_of_evolution (traj := fun s => ((fun i => x i + v i * s + a i * s ^ 2 / 2),
      (fun i => v i + a i * s))) ⟨k, u, (x, v), t⟩ (m.environment_stays k (x, v))
    ha hd hdε (by rw [hReset]; exact hEvol)

/-- Staying where one is solves every ODE. -/
theorem zeroFlow_isEvolution {D S : Type} [Evolvable D S] (ode : D) (domain : S → Prop) (s : S)
    (h : domain s) : IsEvolution (fun _ => s) (Evolvable.denotation ode) domain s 0 :=
  ⟨rfl, fun _ _ => h, Evolvable.zero_duration ode s⟩

/-- Every command of the controller is taken on some run, by a cycle whose flow has length `0`,
from where the plant's domain holds. -/
theorem reaches_of_controller {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    {plant : Plant S C K D} (m : SimpleTimeTriggeredModel plant) (k : K) (u c : C) (s : S)
    (t : ℝ) (hc : c ∈ SetM.run (m.controller k u s t))
    (hDom : plant.domain k (m.reset k c s)) :
    ∃ z ∈ SetM.run (m.program ⟨k, u, s, t⟩), z.command = c := by
  have hStep := m.mem_step_of_evolution ⟨k, u, s, t⟩ (m.environment_stays k s) hc le_rfl
    m.period.2.le (zeroFlow_isEvolution _ _ _ hDom)
  exact ⟨_, m.mem_program_step (m.mem_program_self _) hStep, rfl⟩

/-! ## Configurations -/

/-- Car `i` far behind, every other car `j` at `j`. Stopped, `i` passes `Safe_ε` behind whichever
car is next. -/
def farBehind (A b ε : ℝ) (i : Car) : Car → ℝ :=
  fun j => if j = i then -((A / b + 1) * (A / 2 * ε ^ 2) + 1) else j

/-- Car `i` is more than one unit behind every other car. -/
theorem farBehind_lt {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (ε : ℝ) {i j : Car} (hj : j ≠ i) :
    farBehind A b ε i i + 1 ≤ farBehind A b ε i j := by
  have hMargin : 0 ≤ (A / b + 1) * (A / 2 * ε ^ 2) := by positivity
  have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  simp only [farBehind, ↓reduceIte, hj]
  linarith

/-- No two cars share a position. -/
theorem farBehind_ne {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (ε : ℝ) (i : Car) {j k : Car}
    (hjk : j ≠ k) : farBehind A b ε i j ≠ farBehind A b ε i k := by
  by_cases hj : j = i
  · subst hj
    linarith [farBehind_lt hA hb ε (Ne.symm hjk) (i := j)]
  by_cases hk : k = i
  · subst hk
    linarith [farBehind_lt hA hb ε hjk (i := k)]
  simp only [farBehind, ↓reduceIte, hj, hk]
  exact_mod_cast hjk

/-- Stopped cars at distinct positions form a safe lane. -/
theorem laneSafe_stopped {cars : Finset Car} {b B : ℝ} {x : Car → ℝ}
    (hDistinct : ∀ i ∈ cars, ∀ j ∈ cars, i ≠ j → x i ≠ x j) :
    LaneSafe cars b B x (fun _ => 0) :=
  ⟨fun _ _ => le_rfl, hDistinct, fun _ _ _ _ hLead =>
    ⟨hLead.2.2.1.le, fun _ => ⟨hLead.2.2.1, by simpa using hLead.2.2.1, le_rfl, le_rfl⟩⟩⟩

/-- Stopped far behind, car `i` passes `Safe_ε` behind every other car. -/
theorem farBehind_safe {A b B : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (ε : ℝ) {i l : Car} (hl : l ≠ i) :
    Safe_ε A b B ε (farBehind A b ε i) (fun _ => 0) i l := by
  have hLt := farBehind_lt hA hb ε hl
  have hl' : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  simp only [farBehind, ↓reduceIte, hl] at hLt
  simp only [Safe_ε, farBehind, ↓reduceIte, hl]
  norm_num
  linarith

/-- In a lane of at least two cars, car `i` far behind may accelerate: its leader is the
smallest other car. -/
theorem farBehind_mayAccelerate {A b B : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (ε : ℝ)
    {cars : Finset Car} (hTwo : 1 < cars.card) {i : Car} (hi : i ∈ cars) :
    MayAccelerate A b B ε cars i (farBehind A b ε i, fun _ => 0) := by
  have hOthers : (cars.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
    omega
  let l := (cars.erase i).min' hOthers
  have hlMem : l ∈ cars.erase i := Finset.min'_mem _ _
  obtain ⟨hli, hl⟩ := Finset.mem_erase.mp hlMem
  refine ⟨l, ⟨hi, hl, by linarith [farBehind_lt hA hb ε hli], fun k hk ⟨hki, hkl⟩ => ?_⟩,
    farBehind_safe hA hb ε hli⟩
  right
  have hlk : l < k := lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hki, hk⟩))
    (Ne.symm hkl)
  simp only [farBehind, ↓reduceIte, hli, hki]
  exact_mod_cast hlk

/-- A follower `f` at `p` with speed `2bε` behind a stopped leader `l` at `3bε²`, and every other
car stopped further ahead, at `3bε² + 1 + j`. -/
def tailgatePos (b ε p : ℝ) (f l : Car) : Car → ℝ :=
  fun j => if j = f then p else if j = l then 3 * b * ε ^ 2 else 3 * b * ε ^ 2 + 1 + j

/-- Only the follower moves, with speed `2bε`. -/
def tailgateVel (b ε : ℝ) (f : Car) : Car → ℝ :=
  fun j => if j = f then 2 * b * ε else 0

/-- Every car drives forward. -/
theorem tailgateVel_nonneg {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) (f j : Car) :
    0 ≤ tailgateVel b ε f j := by
  unfold tailgateVel
  split_ifs <;> positivity

/-- Keeping its speed for `ε`, the follower moves from `0` to `2bε²`. -/
theorem tailgate_flow (b ε : ℝ) (f l : Car) {a : Accel} (ha : ∀ j, a j = 0) :
    (fun j => tailgatePos b ε 0 f l j + tailgateVel b ε f j * ε + a j * ε ^ 2 / 2) =
        tailgatePos b ε (2 * b * ε ^ 2) f l ∧
      (fun j => tailgateVel b ε f j + a j * ε) = tailgateVel b ε f := by
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · simp only [tailgatePos, tailgateVel, ha]
    split_ifs <;> ring
  · simp only [ha, zero_mul, add_zero]

/-- While the follower is behind `l`, `l` is its leader: every other car is further ahead. -/
theorem tailgate_leader {b ε p : ℝ} {cars : Finset Car} {f l : Car} (hfl : f ≠ l)
    (hf : f ∈ cars) (hl : l ∈ cars) (hp : p < 3 * b * ε ^ 2) :
    l.IsLeaderOf f cars (tailgatePos b ε p f l) := by
  refine ⟨hf, hl, ?_, fun k _ ⟨hkf, hkl⟩ => Or.inr ?_⟩
  · simp only [tailgatePos, ↓reduceIte, Ne.symm hfl]
    exact hp
  · simp only [tailgatePos, ↓reduceIte, Ne.symm hfl, hkf, hkl]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

/-- At `0` the follower is safely behind the leader: it stops at `2bε²`. -/
theorem tailgate_behind {b B ε : ℝ} (hb : 0 < b) (hε : 0 < ε) {f l : Car} (hfl : f ≠ l) :
    f.IsBehind l b B (tailgatePos b ε 0 f l) (tailgateVel b ε f) := by
  have hbε : 0 < b * ε ^ 2 := by positivity
  have hStop : (2 * b * ε) ^ 2 / (2 * b) = 2 * b * ε ^ 2 := by
    field_simp
  simp only [Car.IsBehind, tailgatePos, tailgateVel, ↓reduceIte, Ne.symm hfl, hStop]
  refine ⟨by linarith, fun _ => ⟨by linarith, by norm_num; linarith, by positivity, le_rfl⟩⟩

/-- At `2bε²` the follower is not safely behind the leader: it stops at `4bε²`. -/
theorem tailgate_not_behind {b B ε : ℝ} (hb : 0 < b) (hε : 0 < ε) {f l : Car} (hfl : f ≠ l) :
    ¬ f.IsBehind l b B (tailgatePos b ε (2 * b * ε ^ 2) f l) (tailgateVel b ε f) := by
  have hbε : 0 < b * ε ^ 2 := by positivity
  have hStop : (2 * b * ε) ^ 2 / (2 * b) = 2 * b * ε ^ 2 := by
    field_simp
  simp only [Car.IsBehind, tailgatePos, tailgateVel, ↓reduceIte, Ne.symm hfl, hStop]
  intro h
  obtain ⟨-, h, -⟩ := h.2 hfl
  norm_num at h
  linarith

/-- At `0` the lane is safe. -/
theorem tailgate_laneSafe {b B ε : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hε : 0 < ε)
    {cars : Finset Car} {f l : Car} (hfl : f ≠ l) (hf : f ∈ cars) (hl : l ∈ cars) :
    LaneSafe cars b B (tailgatePos b ε 0 f l) (tailgateVel b ε f) := by
  have hbε : 0 < b * ε ^ 2 := by positivity
  refine ⟨fun j _ => tailgateVel_nonneg hb hε f j, fun j _ k _ hjk => ?_, fun j _ L _ hL => ?_⟩
  · have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [tailgatePos]
    split_ifs <;> first | (subst_vars; exact absurd rfl hjk) | (intro h; linarith) |
      (intro h; exact hjk (by exact_mod_cast (by linarith : (j : ℝ) = k)))
  by_cases hjf : j = f
  · subst hjf
    -- The follower's only leader is `l`: every other car is ahead of `l`.
    by_cases hLl : L = l
    · subst hLl
      exact tailgate_behind hb hε hfl
    exfalso
    have hLf : L ≠ j := fun h => by subst h; exact lt_irrefl _ hL.2.2.1
    have hL' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    rcases hL.2.2.2 l hl ⟨Ne.symm hfl, Ne.symm hLl⟩ with h | h <;>
      simp only [tailgatePos, ↓reduceIte, Ne.symm hfl, hLf, hLl] at h <;>
      linarith
  · have hLead := hL.2.2.1
    have hvL := tailgateVel_nonneg hb hε f L
    have hB : 0 < B := hb.trans_le hbB
    refine ⟨hLead.le, fun _ => ⟨hLead, ?_, tailgateVel_nonneg hb hε f j, hvL⟩⟩
    have hvj : tailgateVel b ε f j = 0 := by simp only [tailgateVel, hjf, ↓reduceIte]
    rw [hvj]
    have : 0 ≤ tailgateVel b ε f L ^ 2 / (2 * B) := by positivity
    norm_num
    linarith

/-- At `2bε²` the lane is not safe. -/
theorem tailgate_not_laneSafe {b B ε : ℝ} (hb : 0 < b) (hε : 0 < ε) {cars : Finset Car}
    {f l : Car} (hfl : f ≠ l) (hf : f ∈ cars) (hl : l ∈ cars) :
    ¬ LaneSafe cars b B (tailgatePos b ε (2 * b * ε ^ 2) f l) (tailgateVel b ε f) := by
  have hbε : 0 < b * ε ^ 2 := by positivity
  intro h
  exact tailgate_not_behind hb hε hfl
    (h.2.2 f hf l hl (tailgate_leader hfl hf hl (by linarith)))

/-- Keeping their speeds for `ε` from `0`, the cars leave the lane unsafe. -/
theorem tailgate_flow_not_laneSafe {b B ε : ℝ} (hb : 0 < b) (hε : 0 < ε) {cars : Finset Car}
    {f l : Car} (hfl : f ≠ l) (hf : f ∈ cars) (hl : l ∈ cars) {a : Accel} (ha : ∀ j, a j = 0) :
    ¬ LaneSafe cars b B
      (fun j => tailgatePos b ε 0 f l j + tailgateVel b ε f j * ε + a j * ε ^ 2 / 2)
      (fun j => tailgateVel b ε f j + a j * ε) := by
  obtain ⟨hx, hv⟩ := tailgate_flow b ε f l ha
  rw [hx, hv]
  exact tailgate_not_laneSafe hb hε hfl hf hl

/-- Behind the stopped leader, the follower may keep its speed without the test, and every
other car may stay stopped. -/
theorem tailgate_mem_ctrlCar {A b B ε : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (hε : 0 < ε) {cars : Finset Car} {f l : Car} (hfl : f ≠ l) (hf : f ∈ cars) (hl : l ∈ cars)
    (j : Car) :
    (0 : ℝ) ∈ SetM.run (ctrlCar A b B (fun _ _ _ _ => True) cars j (tailgatePos b ε 0 f l)
      (tailgateVel b ε f)) := by
  by_cases hjf : j = f
  · subst hjf
    have hbε : 0 < b * ε ^ 2 := by positivity
    exact mem_ctrlCar_accelerate (tailgate_leader hfl hf hl (by linarith)) trivial
      ⟨by linarith, hA⟩
  · exact zero_mem_ctrlCar (by simp only [tailgateVel, hjf, ↓reduceIte])

/-! ## Model 1: local lane control -/

/-- Stopped far behind a stopped leader, the follower follows safely. -/
theorem farBehind_following {A b B : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (ε : ℝ) {f l : Car}
    (hfl : f ≠ l) :
    Following b B f l (farBehind A b ε f, fun _ => 0) := by
  have hLt := farBehind_lt hA hb ε (Ne.symm hfl) (i := f)
  exact ⟨by linarith, fun _ => ⟨by linarith, by norm_num; linarith, le_rfl, le_rfl⟩⟩

/-- Whenever on a run the follower passes `Safe_ε`, it can accelerate with `af`. -/
theorem llc_canReach_accelerate (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b)
    (hbB : b ≤ B) {f l : Car} (hfl : f ≠ l) (af : ℝ) (haf : -B ≤ af ∧ af ≤ A) :
    (llc A b B ε hA hb hbB f l).CanReach
      (pre := fun x => Following b B f l x.state)
      (condition := fun x => PassesSafe A b B ε f l x.state)
      (goal := fun x => x.command f = af) := by
  have hB : 0 < B := hb.trans_le hbB
  refine ⟨fun x₀ hx₀ y hy hCondition => ?_, ?_⟩
  · have hDom := ((following_iff hfl y.state).mp (llc_safe A b B ε hA hb hbB f l x₀ hx₀ y hy)).2
    obtain ⟨⟨⟩, u, ⟨x, v⟩, t⟩ := y
    have hSafe : Safe_ε A b B ε x v f l := hCondition
    let a : Accel := Function.update (Function.update u l 0) f af
    have ha : a ∈ SetM.run ((llc A b B ε hA hb hbB f l).controller () u (x, v) t) := by
      setm_mem
    obtain ⟨z, hz, hCmd⟩ :=
      reaches_of_controller (llc A b B ε hA hb hbB f l) () u a (x, v) t ha hDom
    exact ⟨z, hz, by rw [hCmd]; exact Function.update_self _ _ _⟩
  · exact ⟨⟨(), fun _ => 0, (farBehind A b ε f, fun _ => 0), 0⟩,
      farBehind_following (B := B) hA hb ε hfl, _,
      (llc A b B ε hA hb hbB f l).mem_program_self _, farBehind_safe hA hb ε (Ne.symm hfl)⟩

/-- Whenever on a run the follower is stopped, it can stay stopped. -/
theorem llc_canReach_stay (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    (llc A b B ε hA hb hbB f l).CanReach
      (pre := fun x => Following b B f l x.state)
      (condition := fun x => Stopped f x.state)
      (goal := fun x => x.command f = 0) := by
  have hB : 0 < B := hb.trans_le hbB
  refine ⟨fun x₀ hx₀ y hy hCondition => ?_, ?_⟩
  · have hDom := ((following_iff hfl y.state).mp (llc_safe A b B ε hA hb hbB f l x₀ hx₀ y hy)).2
    obtain ⟨⟨⟩, u, ⟨x, v⟩, t⟩ := y
    have hvf : v f = 0 := hCondition
    let a : Accel := Function.update (Function.update u l 0) f 0
    have ha : a ∈ SetM.run ((llc A b B ε hA hb hbB f l).controller () u (x, v) t) := by
      setm_mem
    obtain ⟨z, hz, hCmd⟩ :=
      reaches_of_controller (llc A b B ε hA hb hbB f l) () u a (x, v) t ha hDom
    exact ⟨z, hz, by rw [hCmd]; exact Function.update_self _ _ _⟩
  · exact ⟨⟨(), fun _ => 0, (farBehind A b ε f, fun _ => 0), 0⟩,
      farBehind_following (B := B) hA hb ε hfl, _,
      (llc A b B ε hA hb hbB f l).mem_program_self _, rfl⟩

/-- Without `Safe_ε`, the follower can come too close to the leader. -/
theorem llc_testNeeded (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    (llc A b B ε hA hb hbB f l).ControllerNeeded
      (pre := fun x => Following b B f l x.state)
      (post := fun x => Following b B f l x.state)
      (relaxed := llcUnchecked A b B f l) := by
  have hB : 0 < B := hb.trans_le hbB
  have hRelaxes : ∀ k c s t, SetM.run ((llc A b B ε hA hb hbB f l).controller k c s t) ⊆
      SetM.run (llcUnchecked A b B f l k c s t) := by
    rintro k c ⟨x, v⟩ t
    refine subset_bind subset_rfl fun a _ => ?_
    unfold f_ctrl f_unchecked
    refine subset_orElse subset_rfl (subset_orElse ?_ subset_rfl)
    split_ifs
    · exact subset_rfl
    · rw [abort_bind]
      exact subset_abort
  refine ⟨hRelaxes, ?_⟩
  let m : SimpleTimeTriggeredModel (llcPlant f l) := { llc A b B ε hA hb hbB f l with
    controller := llcUnchecked A b B f l
    controller_total := fun k c s t =>
      ((llc A b B ε hA hb hbB f l).controller_total k c s t).mono (hRelaxes k c s t) }
  let x := tailgatePos b ε 0 f l
  let v := tailgateVel b ε f
  let x₀ : Config Unit Accel OdeSt := ⟨(), fun _ => 0, (x, v), 0⟩
  let a : Accel := Function.update (Function.update (fun _ => 0) l 0) f 0
  have ha0 : ∀ j, a j = 0 := fun j => by
    simp only [a, Function.update_apply]
    split_ifs <;> rfl
  have hc : a ∈ SetM.run (llcUnchecked A b B f l () x₀.command x₀.state x₀.time) := by
    setm_mem
  have hEvol := constantAcceleration_evolution ({f, l} : Set Car) a x v
    ((llcPlant f l).domain ()) ε fun s _ => by
      change 0 ≤ v f + a f * s ∧ 0 ≤ v l + a l * s
      rw [ha0, ha0, zero_mul, add_zero, add_zero]
      exact ⟨tailgateVel_nonneg hb ε.2 f f, tailgateVel_nonneg hb ε.2 f l⟩
  have hStep := m.mem_step_of_evolution x₀ (Set.mem_singleton _) hc ε.2.le le_rfl hEvol
  refine ⟨x₀, tailgate_behind hb ε.2 hfl, _, m.mem_program_step (m.mem_program_self x₀) hStep,
    ?_⟩
  obtain ⟨hx, hv⟩ := tailgate_flow b ε f l ha0
  simp only [Following, x, v]
  rw [hx, hv]
  exact tailgate_not_behind hb ε.2 hfl

/-! ## Model 2: global lane control -/

/-- The command that lets car `i` accelerate with `ai` and brakes every other moving car of
`active` with `B`. -/
def accelerateOne (active : Finset Car) (B : ℝ) (v : Car → ℝ) (i : Car) (ai : ℝ) : Accel :=
  Function.update (fun j => if j ∈ active ∧ 0 < v j then -B else 0) i ai

/-- The controller of a lane may let car `i` accelerate behind its leader where it passes
`Safe_ε`, and brake every other moving car. -/
theorem accelerateOne_mem_laneController {A b B ε : ℝ} (hbB : b ≤ B) {cars : Finset Car}
    {x v : Car → ℝ} (hDom : ∀ j ∈ cars, 0 ≤ v j) {i : Car}
    (hMay : MayAccelerate A b B ε cars i (x, v)) {ai : ℝ} (hai : -B ≤ ai ∧ ai ≤ A) :
    accelerateOne cars B v i ai ∈ SetM.run (laneController A b B ε cars x v) := by
  obtain ⟨l, hl, hSafe⟩ := hMay
  refine mem_laneController_of _ (fun j hj => ?_) fun j hj => ?_
  · by_cases hji : j = i
    · subst hji
      rw [accelerateOne, Function.update_self]
      exact mem_ctrlCar_accelerate hl hSafe hai
    · simp only [accelerateOne, Function.update_of_ne hji, hj, true_and]
      exact brake_mem_ctrlCar hbB (hDom j hj)
  · have hji : j ≠ i := fun h => hj (h ▸ hl.1)
    simp only [accelerateOne, Function.update_of_ne hji, hj, false_and, ↓reduceIte]

/-- Whenever on a run car `i` of the lane passes `Safe_ε` behind its leader, it can accelerate
with `ai`. -/
theorem glc_canReach_accelerate (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b)
    (hbB : b ≤ B) {cars : Finset Car} (hTwo : 1 < cars.card) {i : Car} (hi : i ∈ cars)
    (ai : ℝ) (hai : -B ≤ ai ∧ ai ≤ A) :
    (glc A b B ε hbB cars).CanReach
      (pre := fun x => SafeLane b B cars x.state)
      (condition := fun x => MayAccelerate A b B ε cars i x.state)
      (goal := fun x => x.command i = ai) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k₀, u₀, ⟨x₀, v₀⟩, t₀⟩ hx₀ ⟨k, u, ⟨x, v⟩, t⟩ hy hMay
    have hSafe : LaneSafe cars b B x v :=
      (glc_safety A b B ε hA hb hbB cars).ensures ⟨k₀, u₀, (x₀, v₀), t₀⟩ hx₀ _ hy
    obtain ⟨z, hz, hCmd⟩ := reaches_of_controller (glc A b B ε hbB cars) k u
      (accelerateOne cars B v i ai) (x, v) t
      (accelerateOne_mem_laneController hbB hSafe.1 hMay hai) hSafe.1
    exact ⟨z, hz, by rw [hCmd]; exact Function.update_self _ _ _⟩
  · exact ⟨⟨(), fun _ => 0, (farBehind A b ε i, fun _ => 0), 0⟩,
      laneSafe_stopped fun _ _ _ _ h => farBehind_ne hA hb ε i h, _,
      (glc A b B ε hbB cars).mem_program_self _, farBehind_mayAccelerate hA hb ε hTwo hi⟩

/-- Whenever on a run car `i` is stopped, it can stay stopped. -/
theorem glc_canReach_stay (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {cars : Finset Car} (hCars : cars.Nonempty) (i : Car) :
    (glc A b B ε hbB cars).CanReach
      (pre := fun x => SafeLane b B cars x.state)
      (condition := fun x => Stopped i x.state)
      (goal := fun x => x.command i = 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k₀, u₀, ⟨x₀, v₀⟩, t₀⟩ hx₀ ⟨k, u, ⟨x, v⟩, t⟩ hy hStop
    have hSafe : LaneSafe cars b B x v :=
      (glc_safety A b B ε hA hb hbB cars).ensures ⟨k₀, u₀, (x₀, v₀), t₀⟩ hx₀ _ hy
    obtain ⟨z, hz, hCmd⟩ := reaches_of_controller (glc A b B ε hbB cars) k u _ (x, v) t
      (brake_mem_laneController A b B ε hbB cars x v hSafe.1) hSafe.1
    have hvi : v i = 0 := hStop
    exact ⟨z, hz, by simp [hCmd, hvi]⟩
  · exact ⟨⟨(), fun _ => 0, (fun j => j, fun _ => 0), 0⟩,
      laneSafe_stopped fun _ _ _ _ h => by exact_mod_cast h, _,
      (glc A b B ε hbB cars).mem_program_self _, rfl⟩

/-- Without `Safe_ε`, a car of the lane can come too close to its leader. -/
theorem glc_testNeeded (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {cars : Finset Car} (hTwo : 1 < cars.card) :
    (glc A b B ε hbB cars).ControllerNeeded
      (pre := fun x => SafeLane b B cars x.state)
      (post := fun x => SafeLane b B cars x.state)
      (relaxed := fun _ _ (x, v) _ => laneUnchecked A b B cars x v) := by
  have hRelaxes : ∀ k c s t, SetM.run ((glc A b B ε hbB cars).controller k c s t) ⊆
      SetM.run ((fun _ _ (x, v) _ => laneUnchecked A b B cars x v :
        Controller Unit OdeSt Accel) k c s t) := by
    rintro k c ⟨x, v⟩ t
    exact laneController_subset A b B ε cars x v
  refine ⟨hRelaxes, ?_⟩
  obtain ⟨f, hf, l, hl, hfl⟩ := Finset.one_lt_card.mp hTwo
  let m : SimpleTimeTriggeredModel (carsPlant fun _ : Unit => cars) :=
    { glc A b B ε hbB cars with
      controller := fun _ _ (x, v) _ => laneUnchecked A b B cars x v
      controller_total := fun k c s t =>
        ((glc A b B ε hbB cars).controller_total k c s t).mono (hRelaxes k c s t) }
  let x₀ : Config Unit Accel OdeSt :=
    ⟨(), fun _ => 0, (tailgatePos b ε 0 f l, tailgateVel b ε f), 0⟩
  have hc : (fun _ => 0 : Accel) ∈ SetM.run (m.controller () x₀.command x₀.state x₀.time) :=
    mem_laneUnchecked_of _ (fun j _ => tailgate_mem_ctrlCar hA hb hbB ε.2 hfl hf hl j)
      fun _ _ => rfl
  have hStep := carsPlant_step m (fun _ _ _ => rfl) () _ _ _ _ 0 ε hc ε.2.le le_rfl
    fun s _ j _ => by simpa using tailgateVel_nonneg hb ε.2 f j
  exact ⟨x₀, tailgate_laneSafe hb hbB ε.2 hfl hf hl, _,
    m.mem_program_step (m.mem_program_self x₀) hStep,
    tailgate_flow_not_laneSafe hb ε.2 hfl hf hl (a := fun _ => 0) fun _ => rfl⟩

/-! ## Model 3: local highway control -/

/-- Whenever on a run car `i` of the lane passes `Safe_ε` behind its leader, it can accelerate
with `ai`. -/
theorem lhc_canReach_accelerate (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b)
    (hbB : b ≤ B) (i : Car) (ai : ℝ) (hai : -B ≤ ai ∧ ai ≤ A) :
    (lhc A b B ε hbB).CanReach
      (pre := fun x => SafeLane b B x.context x.state)
      (condition := fun x => MayAccelerate A b B ε x.context i x.state)
      (goal := fun x => x.command i = ai) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k₀, u₀, ⟨x₀, v₀⟩, t₀⟩ hx₀ ⟨k, u, ⟨x, v⟩, t⟩ hy hMay
    have hSafe : LaneSafe k b B x v :=
      (lhc_safety A b B ε hA hb hbB).ensures ⟨k₀, u₀, (x₀, v₀), t₀⟩ hx₀ _ hy
    obtain ⟨z, hz, hCmd⟩ := reaches_of_controller (lhc A b B ε hbB) k u
      (accelerateOne k B v i ai) (x, v) t
      (accelerateOne_mem_laneController hbB hSafe.1 hMay hai) hSafe.1
    exact ⟨z, hz, by rw [hCmd]; exact Function.update_self _ _ _⟩
  · have hTwo : 1 < ({i, i + 1} : Finset Car).card := by
      rw [Finset.card_pair (Nat.succ_ne_self i).symm]
      omega
    exact ⟨⟨{i, i + 1}, fun _ => 0, (farBehind A b ε i, fun _ => 0), 0⟩,
      laneSafe_stopped fun _ _ _ _ h => farBehind_ne hA hb ε i h, _,
      (lhc A b B ε hbB).mem_program_self _,
      farBehind_mayAccelerate hA hb ε hTwo (Finset.mem_insert_self _ _)⟩

/-- Whenever on a run car `i` is stopped, it can stay stopped. -/
theorem lhc_canReach_stay (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (i : Car) :
    (lhc A b B ε hbB).CanReach
      (pre := fun x => SafeLane b B x.context x.state)
      (condition := fun x => Stopped i x.state)
      (goal := fun x => x.command i = 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k₀, u₀, ⟨x₀, v₀⟩, t₀⟩ hx₀ ⟨k, u, ⟨x, v⟩, t⟩ hy hStop
    have hSafe : LaneSafe k b B x v :=
      (lhc_safety A b B ε hA hb hbB).ensures ⟨k₀, u₀, (x₀, v₀), t₀⟩ hx₀ _ hy
    obtain ⟨z, hz, hCmd⟩ := reaches_of_controller (lhc A b B ε hbB) k u _ (x, v) t
      (brake_mem_laneController A b B ε hbB k x v hSafe.1) hSafe.1
    have hvi : v i = 0 := hStop
    exact ⟨z, hz, by simp [hCmd, hvi]⟩
  · exact ⟨⟨∅, fun _ => 0, (fun _ => 0, fun _ => 0), 0⟩, ⟨by simp, by simp, by simp⟩, _,
      (lhc A b B ε hbB).mem_program_self _, rfl⟩

/-- Without `Safe_ε`, a car of the lane can come too close to its leader. -/
theorem lhc_testNeeded (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) :
    (lhc A b B ε hbB).ControllerNeeded
      (pre := fun x => SafeLane b B x.context x.state)
      (post := fun x => SafeLane b B x.context x.state)
      (relaxed := fun cars _ (x, v) _ => laneUnchecked A b B cars x v) := by
  have hRelaxes : ∀ k c s t, SetM.run ((lhc A b B ε hbB).controller k c s t) ⊆
      SetM.run ((fun cars _ (x, v) _ => laneUnchecked A b B cars x v :
        Controller (Finset Car) OdeSt Accel) k c s t) := by
    rintro k c ⟨x, v⟩ t
    exact laneController_subset A b B ε k x v
  refine ⟨hRelaxes, ?_⟩
  have hf : (0 : Car) ∈ ({0, 1} : Finset Car) := by simp
  have hl : (1 : Car) ∈ ({0, 1} : Finset Car) := by simp
  let m : SimpleTimeTriggeredModel (carsPlant fun cars : Finset Car => cars) :=
    { lhc A b B ε hbB with
      controller := fun cars _ (x, v) _ => laneUnchecked A b B cars x v
      controller_total := fun k c s t =>
        ((lhc A b B ε hbB).controller_total k c s t).mono (hRelaxes k c s t) }
  let x₀ : Config (Finset Car) Accel OdeSt :=
    ⟨{0, 1}, fun _ => 0, (tailgatePos b ε 0 0 1, tailgateVel b ε 0), 0⟩
  have hc : (fun _ => 0 : Accel) ∈
      SetM.run (m.controller x₀.context x₀.command x₀.state x₀.time) :=
    mem_laneUnchecked_of _ (fun j _ => tailgate_mem_ctrlCar hA hb hbB ε.2 zero_ne_one hf hl j)
      fun _ _ => rfl
  have hStep := carsPlant_step m (fun _ _ _ => rfl) _ _ _ _ _ 0 ε hc ε.2.le le_rfl
    fun s _ j _ => by simpa using tailgateVel_nonneg hb ε.2 0 j
  exact ⟨x₀, tailgate_laneSafe hb hbB ε.2 zero_ne_one hf hl, _,
    m.mem_program_step (m.mem_program_self x₀) hStep,
    tailgate_flow_not_laneSafe hb ε.2 zero_ne_one hf hl (a := fun _ => 0) fun _ => rfl⟩

/-! ## Model 4: global highway control -/

/-- Whenever on a run car `i` may accelerate in every lane it occupies, it can accelerate with
`ai`. -/
theorem ghc_canReach_accelerate (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b)
    (hbB : b ≤ B) {lanes : Finset Lane} (hLanes : lanes.Nonempty) (i : Car) (ai : ℝ)
    (hai : -B ≤ ai ∧ ai ≤ A) :
    (ghc A b B ε hbB lanes).CanReach
      (pre := fun x => SafeHighway b B lanes x.context x.state)
      (condition := MayAccelerateEverywhere A b B ε lanes i)
      (goal := fun x => x.command i = ai) := by
  refine ⟨?_, ?_⟩
  · rintro x₀ hx₀ ⟨k, u, ⟨x, v⟩, t⟩ hy ⟨hiAct, hMay⟩
    have hSafe : SafeHighway b B lanes k (x, v) := ghc_safe A b B ε hA hb hbB lanes x₀ hx₀ _ hy
    have hDom : ∀ j ∈ lanes.biUnion k, 0 ≤ v j := fun j hj => by
      obtain ⟨L, hL, hjL⟩ := Finset.mem_biUnion.mp hj
      exact (hSafe L hL).1 j hjL
    have hc : accelerateOne (lanes.biUnion k) B v i ai ∈
        SetM.run (ghcController A b B lanes (Safe_ε A b B ε) k x v) := by
      refine mem_ghcController_of _ (fun j hj L hL hjL => ?_) fun j hj => ?_
      · by_cases hji : j = i
        · subst hji
          obtain ⟨l, hl, hS⟩ := hMay L hL hjL
          rw [accelerateOne, Function.update_self]
          exact mem_ctrlCar_accelerate hl hS hai
        · simp only [accelerateOne, Function.update_of_ne hji, hj, true_and]
          exact brake_mem_ctrlCar hbB (hDom j hj)
      · have hji : j ≠ i := fun h => hj (h ▸ hiAct)
        simp only [accelerateOne, Function.update_of_ne hji, hj, false_and, ↓reduceIte]
    obtain ⟨z, hz, hCmd⟩ :=
      reaches_of_controller (ghc A b B ε hbB lanes) k u _ (x, v) t hc hDom
    exact ⟨z, hz, by rw [hCmd]; exact Function.update_self _ _ _⟩
  · obtain ⟨L₀, hL₀⟩ := hLanes
    have hTwo : 1 < ({i, i + 1} : Finset Car).card := by
      rw [Finset.card_pair (Nat.succ_ne_self i).symm]
      omega
    exact ⟨⟨fun _ => {i, i + 1}, fun _ => 0, (farBehind A b ε i, fun _ => 0), 0⟩,
      fun _ _ => laneSafe_stopped fun _ _ _ _ h => farBehind_ne hA hb ε i h, _,
      (ghc A b B ε hbB lanes).mem_program_self _,
      Finset.mem_biUnion.mpr ⟨L₀, hL₀, Finset.mem_insert_self _ _⟩,
      fun _ _ _ => farBehind_mayAccelerate hA hb ε hTwo (Finset.mem_insert_self _ _)⟩

/-- Whenever on a run car `i` is stopped, it can stay stopped. -/
theorem ghc_canReach_stay (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {lanes : Finset Lane} (hLanes : lanes.Nonempty) (i : Car) :
    (ghc A b B ε hbB lanes).CanReach
      (pre := fun x => SafeHighway b B lanes x.context x.state)
      (condition := fun x => Stopped i x.state)
      (goal := fun x => x.command i = 0) := by
  refine ⟨?_, ?_⟩
  · rintro x₀ hx₀ ⟨k, u, ⟨x, v⟩, t⟩ hy hStop
    have hSafe : SafeHighway b B lanes k (x, v) := ghc_safe A b B ε hA hb hbB lanes x₀ hx₀ _ hy
    have hDom : ∀ j ∈ lanes.biUnion k, 0 ≤ v j := fun j hj => by
      obtain ⟨L, hL, hjL⟩ := Finset.mem_biUnion.mp hj
      exact (hSafe L hL).1 j hjL
    obtain ⟨z, hz, hCmd⟩ := reaches_of_controller (ghc A b B ε hbB lanes) k u _ (x, v) t
      (brake_mem_ghcController A b B hbB lanes _ k x v hDom) hDom
    have hvi : v i = 0 := hStop
    exact ⟨z, hz, by simp [hCmd, hvi]⟩
  · exact ⟨⟨fun _ => ∅, fun _ => 0, (fun _ => 0, fun _ => 0), 0⟩,
      fun _ _ => ⟨by simp, by simp, by simp⟩, _, (ghc A b B ε hbB lanes).mem_program_self _, rfl⟩

/-- Without `Safe_ε`, a car on the highway can come too close to its leader. -/
theorem ghc_testNeeded (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {lanes : Finset Lane} (hLanes : lanes.Nonempty) :
    (ghc A b B ε hbB lanes).ControllerNeeded
      (pre := fun x => SafeHighway b B lanes x.context x.state)
      (post := fun x => SafeHighway b B lanes x.context x.state)
      (relaxed := fun cars _ (x, v) _ =>
        ghcController A b B lanes (fun _ _ _ _ => True) cars x v) := by
  have hRelaxes : ∀ k c s t, SetM.run ((ghc A b B ε hbB lanes).controller k c s t) ⊆
      SetM.run ((fun cars _ (x, v) _ =>
        ghcController A b B lanes (fun _ _ _ _ => True) cars x v :
          Controller (Lane → Finset Car) OdeSt Accel) k c s t) := by
    rintro k c ⟨x, v⟩ t
    exact ghcController_subset A b B lanes (fun _ _ _ _ _ => trivial) k x v
  refine ⟨hRelaxes, ?_⟩
  obtain ⟨L₀, hL₀⟩ := hLanes
  have hf : (0 : Car) ∈ ({0, 1} : Finset Car) := by simp
  have hl : (1 : Car) ∈ ({0, 1} : Finset Car) := by simp
  let m : SimpleTimeTriggeredModel
      (carsPlant fun cars : Lane → Finset Car => lanes.biUnion cars) :=
    { ghc A b B ε hbB lanes with
      controller := fun cars _ (x, v) _ =>
        ghcController A b B lanes (fun _ _ _ _ => True) cars x v
      controller_total := fun k c s t =>
        ((ghc A b B ε hbB lanes).controller_total k c s t).mono (hRelaxes k c s t) }
  let x₀ : Config (Lane → Finset Car) Accel OdeSt :=
    ⟨fun _ => {0, 1}, fun _ => 0, (tailgatePos b ε 0 0 1, tailgateVel b ε 0), 0⟩
  have hc : (fun _ => 0 : Accel) ∈
      SetM.run (m.controller x₀.context x₀.command x₀.state x₀.time) :=
    mem_ghcController_of _
      (fun j _ _ _ _ => tailgate_mem_ctrlCar hA hb hbB ε.2 zero_ne_one hf hl j) fun _ _ => rfl
  have hStep := carsPlant_step m (fun _ _ _ => rfl) _ _ _ _ _ 0 ε hc ε.2.le le_rfl
    fun s _ j _ => by simpa using tailgateVel_nonneg hb ε.2 0 j
  exact ⟨x₀, fun _ _ => tailgate_laneSafe hb hbB ε.2 zero_ne_one hf hl, _,
    m.mem_program_step (m.mem_program_self x₀) hStep, fun h =>
      tailgate_flow_not_laneSafe hb ε.2 zero_ne_one hf hl (a := fun _ => 0) (fun _ => rfl)
        (h L₀ hL₀)⟩

end FM11.Structured
