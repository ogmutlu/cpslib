import CPSLib.Stdlib.ModelFacts
import CPSLib.Tactic.ShowHP
import CPSLib.Examples.FM11.Proof

/-!
# Event- and time-triggered global highway control (FM11)

Several lanes of cars, as an event-triggered and a time-triggered model of
`CPSLib.Stdlib.Models`. The population update and the per-lane car controller follow FM11, and
the proofs reuse the FM11 lane proofs.

- The context is the lane membership `Lane → Finset Car`. The environment deletes and admits cars.
- The controller is `ghcController`, one imperative `do` block, as in lane control: every
  active car chooses an acceleration that every lane it occupies allows. Braking is always
  among them. `mem_ghcController` lists what it may command.
- The time-triggered model has the same environment, the response-time guard and a period.
- The models come first. Only the two facts they need when they are defined, that the
  population may stay and that every car may brake, are proved before them; the results follow
  in `CPSLib.Ghc.Proofs`.
- Safety is `ghcTimed_safety`: two obligations. Refinement is
  `SimpleTimeTriggeredModel.refines_event` with two more. Liveness is `ghcTimed_continues`: from
  a safe highway, whatever is decided, the run can go on past every time.
- `ghcTimed_verified` assembles them field by field, for a highway with at least one lane.
-/

noncomputable section

open CPSLib Std.WP

namespace CPSLib.Ghc

open FM11

abbrev Pos := (Car → ℝ) -- x
abbrev Vel := (Car → ℝ) -- v
abbrev OdeSt := Pos × Vel
abbrev Accel := Car → ℝ
abbrev Qode := Set Car × (OdeSt → OdeSt)

/-- Discrete population update before each control cycle: lane-wise deletion then creation. -/
def ghcUpdate (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car)
    (x v : Car → ℝ) : SetM (Lane → Finset Car) := do
  let cars ← delete_l lanes cars
  create_l lanes cars b B x v

/-- Multi-lane safety invariant: every lane in `lanes` is `LaneSafe`. -/
def GhcSafe (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car) : OdeSt → Prop
  | (x, v) => ∀ l ∈ lanes, LaneSafe (cars l) b B x v

/-- Per-car lane controller, following `FM11.ctrl_i` with a pluggable normal-mode `guard`. -/
def ghcCtrlCar (A b B : ℝ) (guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop)
    (cars : Finset Car) (i : Car) (x v : Car → ℝ) : SetM ℝ :=
  (do
    let ai ← choose ℝ
    ensure (-B ≤ ai ∧ ai ≤ -b)
    return ai)
    <|>
  (do
    let l ← chooseFrom {l | l.IsLeaderOf i cars x}
    ensure (guard x v i l)
    let ai ← choose ℝ
    ensure (-B ≤ ai ∧ ai ≤ A)
    return ai)
    <|>
  (do
    ensure (v i = 0)
    return 0)

/-- Lane-wise global controller, following `FM11.ctrl_n_l`: each active car chooses one
acceleration allowed by every lane it occupies. -/
def ghcController (A b B : ℝ) (lanes : Finset Lane)
    (guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop)
    (cars : Lane → Finset Car) (x v : Car → ℝ) : SetM Accel := do
  let mut a_res : Accel := fun _ => 0
  for i in (lanes.biUnion cars).toList do
    let ai ← choose ℝ
    for l in lanes.toList do
      if i ∈ cars l then
        ensure (ai ∈ SetM.run (ghcCtrlCar A b B guard (cars l) i x v))
    a_res := Function.update a_res i ai
  return a_res

/-- The cars of all lanes move forward. The lane membership is the context. -/
def ghcPlant (lanes : Finset Lane) : Plant (Lane → Finset Car) OdeSt Accel Qode where
  dynamics cars a := ((lanes.biUnion cars : Set Car), fun (_, v) => (v, a))
  domain cars := fun (_, v) => ∀ i ∈ lanes.biUnion cars, 0 ≤ v i

/-- The event region for GHC: every lane maintains pairwise weak stopping-distance order. -/
def ghcEventRegion (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car) : OdeSt → Prop :=
  fun (x, v) =>
    ∀ l ∈ lanes, ∀ i ∈ cars l, ∀ j ∈ cars l,
      x j ≤ x i ∨ x i + v i ^ 2 / (2 * b) ≤ x j + v j ^ 2 / (2 * B)

/-! ## Obligations of the models

The models below need two facts when they are defined: the environment can leave the population
as it is (`ghcUpdate_mem_self`), and every car may brake (`ghcController_total`). They, and what
they rest on, are proved here; all other proofs follow the models.

The controller is `ghcController` above, one imperative `do` block: every active car chooses an
acceleration that the lane controller `ghcCtrlCar` of every lane it occupies allows, and
inactive cars get `0`. `mem_ghcController` lists what it may command. -/

namespace Proofs

private theorem mem_ghcCtrlCar_iff {A b B : ℝ}
    {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop}
    {cars : Finset Car} {i : Car} {x v : Car → ℝ} {ai : ℝ} :
    ai ∈ SetM.run (ghcCtrlCar A b B guard cars i x v) ↔
      (-B ≤ ai ∧ ai ≤ -b) ∨
      (∃ l, l.IsLeaderOf i cars x ∧ guard x v i l ∧ -B ≤ ai ∧ ai ≤ A) ∨
      (v i = 0 ∧ ai = 0) := by
  simp only [ghcCtrlCar, mem_run_orElse, mem_run_bind, mem_run_choose, mem_run_chooseFrom,
    mem_run_ensure, mem_run_pure, Set.mem_ofPred_eq, true_and, exists_const]
  constructor
  · rintro (⟨_, h, rfl⟩ | ⟨l, hl, hg, _, ha, rfl⟩ | ⟨hv, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨l, hl, hg, ha⟩)
    · exact Or.inr (Or.inr ⟨hv, rfl⟩)
  · rintro (h | ⟨l, hl, hg, ha⟩ | ⟨hv, rfl⟩)
    · exact Or.inl ⟨ai, h, rfl⟩
    · exact Or.inr (Or.inl ⟨l, hl, hg, ai, ha, rfl⟩)
    · exact Or.inr (Or.inr ⟨hv, rfl⟩)

/-- The lane loop: every lane the car occupies allows `ai`. -/
private theorem forIn_lanes_iff {A b B : ℝ}
    {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop}
    {cars : Lane → Finset Car} {i : Car} {x v : Car → ℝ} {ai : ℝ}
    (ls : List Lane) (u : PUnit) :
    u ∈ SetM.run (ForIn.forIn ls PUnit.unit (fun l _ => do
      if i ∈ cars l then
        ensure (ai ∈ SetM.run (ghcCtrlCar A b B guard (cars l) i x v))
      return ForInStep.yield PUnit.unit)) ↔
      ∀ l ∈ ls, i ∈ cars l → ai ∈ SetM.run (ghcCtrlCar A b B guard (cars l) i x v) := by
  induction ls with
  | nil =>
    cases u
    simp only [List.forIn_nil, mem_run_pure, List.not_mem_nil, false_implies, implies_true]
  | cons l ls ih =>
    simp only [List.forIn_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with hi
    · simp only [bind_assoc, pure_bind, mem_run_bind, mem_run_ensure, exists_const, ih]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun _ => h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1 hi, h2⟩⟩
    · simp only [pure_bind, ih]
      exact ⟨fun h => ⟨fun h' => absurd h' hi, h⟩, fun ⟨_, h⟩ => h⟩

/-- The car loop: every listed car gets an acceleration that all its lanes allow, and every
other car keeps its initial value. -/
private theorem forIn_cars_iff {A b B : ℝ} {lanes : Finset Lane}
    {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop}
    {cars : Lane → Finset Car} {x v : Car → ℝ} (is : List Car) (hNodup : is.Nodup)
    (init a : Accel) :
    a ∈ SetM.run (ForIn.forIn is init (fun i a_res => do
        let ai ← choose ℝ
        for l in lanes.toList do
          if i ∈ cars l then
            ensure (ai ∈ SetM.run (ghcCtrlCar A b B guard (cars l) i x v))
        return ForInStep.yield (Function.update a_res i ai))) ↔
      (∀ i ∈ is, ∀ l ∈ lanes, i ∈ cars l →
        a i ∈ SetM.run (ghcCtrlCar A b B guard (cars l) i x v)) ∧
      ∀ i, i ∉ is → a i = init i := by
  induction is generalizing init with
  | nil =>
    simp only [List.forIn_nil, mem_run_pure, List.not_mem_nil, false_implies, implies_true,
      true_and, not_false_eq_true, forall_const]
    exact ⟨fun h => h ▸ fun _ => rfl, fun h => funext h⟩
  | cons i is ih =>
    obtain ⟨hi, hNodup⟩ := List.nodup_cons.mp hNodup
    simp only [List.forIn_cons, bind_assoc, pure_bind, mem_run_bind, mem_run_choose, true_and,
      forIn_lanes_iff, Finset.mem_toList, ih hNodup]
    constructor
    · rintro ⟨ai, -, hP, hQ, hFrame⟩
      have hai : a i = ai := by rw [hFrame i hi, Function.update_self]
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases List.mem_cons.mp hj with rfl | hj
        · rw [hai]
          exact hP
        · exact hQ j hj
      · have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self ..)
        rw [hFrame j fun h => hj (List.mem_cons_of_mem _ h), Function.update_of_ne hji]
    · rintro ⟨hQ, hFrame⟩
      refine ⟨a i, PUnit.unit, hQ i List.mem_cons_self,
        fun j hj => hQ j (List.mem_cons_of_mem _ hj), fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
      · rw [Function.update_of_ne hji]
        exact hFrame j (by simp [hji, hj])

/-- What the controller may command: every active car an acceleration that all its lanes allow,
every other car `0`. -/
theorem mem_ghcController {A b B : ℝ} {lanes : Finset Lane}
    {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop}
    {cars : Lane → Finset Car} {x v : Car → ℝ} {a : Accel} :
    a ∈ SetM.run (ghcController A b B lanes guard cars x v) ↔
      (∀ i ∈ lanes.biUnion cars, ∀ l ∈ lanes, i ∈ cars l →
        a i ∈ SetM.run (ghcCtrlCar A b B guard (cars l) i x v)) ∧
      ∀ i, i ∉ lanes.biUnion cars → a i = 0 := by
  have h := forIn_cars_iff (A := A) (b := b) (B := B) (lanes := lanes) (guard := guard)
    (cars := cars) (x := x) (v := v) (lanes.biUnion cars).toList (Finset.nodup_toList _)
    (fun _ => 0) a
  simpa only [ghcController, bind_assoc, bind_pure, pure_bind, Finset.mem_toList] using h

/-- Every car may brake. -/
theorem ghcController_total {A b B : ℝ} (hbB : b ≤ B) {lanes : Finset Lane}
    {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop}
    {cars : Lane → Finset Car} {x v : Car → ℝ} :
    (SetM.run (ghcController A b B lanes guard cars x v)).Nonempty := by
  classical
  refine ⟨fun i => if i ∈ lanes.biUnion cars then -B else 0,
    mem_ghcController.mpr ⟨?_, ?_⟩⟩
  · intro i hi l _ _
    simp only [hi, ite_true]
    exact mem_ghcCtrlCar_iff.mpr (Or.inl ⟨le_rfl, neg_le_neg hbB⟩)
  · intro i hi
    simp only [hi, ite_false]

private theorem forIn_zero_repeat_self {α : Type} (ls : List Lane)
    (step : Lane → α → SetM α) (init : α) :
    init ∈ SetM.run (ForIn.forIn ls init (fun l acc => do
      let j ← choose ℕ
      let acc' ← ForIn.forIn [:j] acc (fun _ s => do
        let s' ← step l s
        return ForInStep.yield s')
      return ForInStep.yield acc')) := by
  induction ls generalizing init with
  | nil => exact Set.mem_singleton init
  | cons l ls ih =>
    simp only [List.forIn_cons, mem_run_bind, mem_run_choose, true_and]
    refine ⟨ForInStep.yield init, ⟨0, init, ?_, rfl⟩, ih init⟩
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    exact Set.mem_singleton init

/-- The population may stay as it is. -/
theorem ghcUpdate_mem_self {b B : ℝ} {lanes : Finset Lane}
    {cars : Lane → Finset Car} {x v : Car → ℝ} :
    cars ∈ SetM.run (ghcUpdate b B lanes cars x v) := by
  simp only [ghcUpdate, mem_run_bind]
  refine ⟨cars, ?_, ?_⟩
  · have h := forIn_zero_repeat_self lanes.toList
      (fun l cs => do let lc ← delete (cs l); return Function.update cs l lc) cars
    simpa only [delete_l, bind_assoc, bind_pure, pure_bind] using h
  · have h := forIn_zero_repeat_self lanes.toList
      (fun l cs => do let lc ← create (cs l) b B x v; return Function.update cs l lc) cars
    simpa only [create_l, bind_assoc, bind_pure, pure_bind] using h

end Proofs

/-! ## The models -/

/-- Event-triggered GHC. -/
def ghcEvent (A b B : ℝ) (hbB : b ≤ B) (lanes : Finset Lane) :
    SimpleEventTriggeredModel (ghcPlant lanes) Unit where
  -- beyond defaults to the closure of the complement; closedness and coverage are automatic
  events _ := ghcEventRegion b B lanes
  environment cars := fun (x, v) => ghcUpdate b B lanes cars x v
  environment_stays := fun _ (_, _) => Proofs.ghcUpdate_mem_self
  controller cars _ := fun (x, v) _ =>
    ghcController A b B lanes (fun x v i k => i.IsBehind k b B x v) cars x v
  controller_total _ _ := fun (_, _) _ => Proofs.ghcController_total hbB

/-- Time-triggered GHC: the same environment, the response-time guard and a period. -/
def ghcTimed (A b B : ℝ) (hbB : b ≤ B) (ε : PosReal) (lanes : Finset Lane) :
    SimpleTimeTriggeredModel (ghcPlant lanes) where
  period := ε
  environment cars := fun (x, v) => ghcUpdate b B lanes cars x v
  environment_stays := fun _ (_, _) => Proofs.ghcUpdate_mem_self
  controller cars _ := fun (x, v) _ => ghcController A b B lanes (Safe_ε A b B ε) cars x v
  controller_total _ _ := fun (_, _) _ => Proofs.ghcController_total hbB

#show_hp ghcEvent

#show_hp ghcTimed

/-! ## Proofs -/

namespace Proofs

/-! ### Refinement -/

private theorem ghcUpdate_preserves_ghcSafe {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    {lanes : Finset Lane} {cars cars' : Lane → Finset Car} {x v : Car → ℝ}
    (hSafe : GhcSafe b B lanes cars (x, v))
    (hUpd : cars' ∈ SetM.run (ghcUpdate b B lanes cars x v)) :
    GhcSafe b B lanes cars' (x, v) := by
  simp only [ghcUpdate, mem_run_bind] at hUpd
  obtain ⟨cars₁, hDel, hCre⟩ := hUpd
  have hSafe₁ := (delete_l'.spec lanes cars b B x v).le_wp ⟨⟨hb, hbB⟩, hSafe⟩ cars₁ hDel
  exact (create_l'.spec lanes cars₁ b B x v).le_wp ⟨⟨hb, hbB⟩, hSafe₁⟩ cars' hCre

/-- The one flow fact: if every car's acceleration is a permitted lane choice, a period of
motion keeps every lane safe. It reuses `FM11.dyn_laneSafe`. -/
private theorem ghcFlow_preserves_ghcSafe {A b B : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {ε : PosReal} {lanes : Finset Lane} {cars : Lane → Finset Car} {x v : Car → ℝ}
    {a : Accel} (hSafe : GhcSafe b B lanes cars (x, v))
    (hChoice : ∀ l ∈ lanes, ∀ i ∈ cars l, CarChoice A b B ε (cars l) i x v (a i)) :
    (ghcPlant lanes).StaysIn (GhcSafe b B lanes cars) ε cars a (x, v) := by
  rintro ⟨⟨x₀, v₀⟩, t₀⟩ ⟨hEqSt, rfl⟩ ⟨⟨x₁, v₁⟩, t₁⟩ hEvol
  rcases Prod.mk.inj hEqSt with ⟨hX0, hV0⟩
  subst hX0 hV0
  obtain ⟨dur, hDur, traj, ⟨hTraj0, hTrajDom, hQode, hClock⟩, hTrajEnd⟩ :=
    (mem_evolve_iff _ _ _ _).mp hEvol
  let active := lanes.biUnion cars
  let trajXva : ℝ → xva × ℝ := fun t => (((traj t).1.1, (traj t).1.2, a), (traj t).2)
  have hXvaEvol : IsEvolution trajXva (Evolvable.denotation (motion active, time))
      (domain (ε : ℝ) active) ((x₀, v₀, a), 0) dur := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [trajXva, hTraj0]
    · intro t ht
      exact ⟨(hTrajDom t ht).2, (hTrajDom t ht).1⟩
    · intro t ht
      have hQ := hQode t ht
      exact ⟨hQ.1, hQ.2, fun i _ => hasDerivWithinAt_const t (Set.Icc 0 dur) (a i)⟩
    · exact hClock
  have hDynMem : (x₁, v₁, a) ∈ SetM.run (dyn (ε : ℝ) active x₀ v₀ a) := by
    unfold dyn
    simp only [mem_run_bind, mem_run_pure]
    refine ⟨((x₁, v₁, a), t₁), ?_, rfl⟩
    have hEnd : trajXva dur = ((x₁, v₁, a), t₁) := by
      simp only [trajXva, hTrajEnd]
    rw [← hEnd]
    exact SemanticODE.mem_evolveSemantic _ _ _ dur trajXva hDur hXvaEvol
  intro l hl
  exact (dyn_laneSafe active (cars l) (Finset.subset_biUnion_of_mem cars hl)
      A b B ε x₀ v₀ a).le_wp
    ⟨⟨hA, hb, hbB, ε.2⟩, hSafe l hl, hChoice l hl⟩ (x₁, v₁, a) hDynMem

/-- The safety argument of time-triggered GHC: two obligations, each a few lines. -/
theorem ghcTimed_safety (A b B : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (ε : PosReal) (lanes : Finset Lane) :
    (ghcTimed A b B hbB ε lanes).Safety (fun cars _ st => GhcSafe b B lanes cars st) where
  environment := by
    rintro cars _ ⟨x, v⟩ hInv cars' hUpd
    exact ghcUpdate_preserves_ghcSafe hb hbB hInv hUpd
  controller := by
    rintro cars u ⟨x, v⟩ _ hInv a ha
    change a ∈ SetM.run (ghcController A b B lanes (Safe_ε A b B ε) cars x v) at ha
    obtain ⟨hAct, -⟩ := mem_ghcController.mp ha
    refine ghcFlow_preserves_ghcSafe hA hb hbB hInv fun l hl i hi => ?_
    rcases mem_ghcCtrlCar_iff.mp (hAct i (Finset.mem_biUnion.mpr ⟨l, hl, hi⟩) l hl hi) with
      hBrake | ⟨k, hLead, hSafe, hAcc⟩ | hStop
    · exact Or.inl hBrake
    · exact Or.inr (Or.inl ⟨k, hLead.2.1, hLead, hSafe, hAcc⟩)
    · exact Or.inr (Or.inr hStop)

/-- Every run of time-triggered GHC keeps every lane safe. -/
theorem ghcTimed_safe (A b B : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) (ε : PosReal)
    (lanes : Finset Lane) (x : Config (Lane → Finset Car) Accel OdeSt)
    (hSafe : GhcSafe b B lanes x.context x.state) :
    ∀ y ∈ SetM.run ((ghcTimed A b B hbB ε lanes).program x),
      GhcSafe b B lanes y.context y.state :=
  (ghcTimed_safety A b B hA hb hbB ε lanes).ensures x hSafe

/-- Time-triggered GHC refines event-triggered GHC from any safe highway state. -/
theorem ghcTimed_refines_ghcEvent (A b B : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (ε : PosReal) (lanes : Finset Lane) (x : Config (Lane → Finset Car) Accel OdeSt)
    (hSafe : GhcSafe b B lanes x.context x.state) :
    SetM.run ((ghcTimed A b B hbB ε lanes).program x) ⊆
      SetM.run ((ghcEvent A b B hbB lanes).program x) := by
  refine (ghcTimed A b B hbB ε lanes).refines_event (ghcEvent A b B hbB lanes)
    (ghcTimed_safety A b B hA hb hbB ε lanes) ?_ (fun _ _ _ _ => subset_rfl) ?_
    (fun _ _ _ => rfl) x hSafe
  · rintro cars' _ ⟨x, v⟩ hInv ⟨⟩ l hl i hi j hj
    by_cases hij : x i ≤ x j
    · by_cases heq : i = j
      · subst heq; exact Or.inl le_rfl
      · have hBeh := laneSafe_pairwise (cars' l) b B hb hbB x v (hInv l hl) i hi j hj hij
        exact Or.inr (hBeh.2 heq).2.1.le
    · exact Or.inl (le_of_not_ge hij)
  · rintro cars u ⟨x, v⟩ _ hInv a ha
    change a ∈ SetM.run (ghcController A b B lanes (Safe_ε A b B ε) cars x v) at ha
    change a ∈ SetM.run
      (ghcController A b B lanes (fun x v i k => i.IsBehind k b B x v) cars x v)
    obtain ⟨hAct, hFrame⟩ := mem_ghcController.mp ha
    refine mem_ghcController.mpr ⟨fun i hi l hl hil => ?_, hFrame⟩
    rcases mem_ghcCtrlCar_iff.mp (hAct i hi l hl hil) with hB | ⟨k, hLead, _, hAcc⟩ | hStop
    · exact mem_ghcCtrlCar_iff.mpr (Or.inl hB)
    · exact mem_ghcCtrlCar_iff.mpr
        (Or.inr (Or.inl ⟨k, hLead, (hInv l hl).2.2 i hil k hLead.2.1 hLead, hAcc⟩))
    · exact mem_ghcCtrlCar_iff.mpr (Or.inr (Or.inr hStop))

/-! ### Liveness -/

/-- A cycle in which the population stays, every moving car brakes with `B` and every stopped
car stays stopped, for a duration `d` of at most one period in which no moving car stops before
its end. The command is written down directly and checked with `mem_ghcController`. -/
private theorem ghcTimed_brake_step (A b B : ℝ) (hb : 0 < b) (hbB : b ≤ B) (ε : PosReal)
    (lanes : Finset Lane) (cars : Lane → Finset Car) (u : Accel) (x v : Car → ℝ) (t d : ℝ)
    (hDom : ∀ i ∈ lanes.biUnion cars, 0 ≤ v i) (hd : 0 ≤ d) (hdε : d ≤ ε)
    (hStops : ∀ i ∈ lanes.biUnion cars, 0 < v i → B * d ≤ v i) :
    let a : Accel := fun i => if i ∈ lanes.biUnion cars ∧ 0 < v i then -B else 0
    ⟨cars, a, ((fun i => x i + v i * d + a i * d ^ 2 / 2), (fun i => v i + a i * d)), t + d⟩ ∈
      SetM.run ((ghcTimed A b B hbB ε lanes).step ⟨cars, u, (x, v), t⟩) := by
  intro a
  have ha : a ∈ SetM.run ((ghcTimed A b B hbB ε lanes).controller cars u (x, v) t) := by
    change a ∈ SetM.run (ghcController A b B lanes (Safe_ε A b B ε) cars x v)
    refine mem_ghcController.mpr ⟨fun i hi l _ _ => ?_, fun i hi => ite_eq_right fun h => hi h.1⟩
    by_cases hv : 0 < v i
    · rw [show a i = -B from ite_eq_left ⟨hi, hv⟩]
      exact mem_ghcCtrlCar_iff.mpr (Or.inl ⟨le_rfl, neg_le_neg hbB⟩)
    · rw [show a i = 0 from ite_eq_right fun h => hv h.2]
      exact mem_ghcCtrlCar_iff.mpr
        (Or.inr (Or.inr ⟨le_antisymm (not_lt.mp hv) (hDom i hi), rfl⟩))
  -- No car's velocity becomes negative before the end.
  have hForward : ∀ s ∈ Set.Icc 0 d, ∀ i ∈ lanes.biUnion cars, 0 ≤ v i + a i * s := by
    intro s hs i hi
    by_cases hv : 0 < v i
    · rw [show a i = -B from ite_eq_left ⟨hi, hv⟩]
      nlinarith [hStops i hi hv, hs.2]
    · rw [show a i = 0 from ite_eq_right fun h => hv h.2, zero_mul, add_zero]
      exact hDom i hi
  exact (ghcTimed A b B hbB ε lanes).mem_step_of_evolution ⟨cars, u, (x, v), t⟩
    ghcUpdate_mem_self ha hd hdε
    (constantAcceleration_evolution _ a x v ((ghcPlant lanes).domain cars) d hForward)

/-- From every state of the domain some run gains a full period, by induction on the number of
moving cars: every cycle either lasts a full period or ends when the slowest moving car stops,
and stopped cars stay stopped. -/
private theorem ghcTimed_gain (A b B : ℝ) (hb : 0 < b) (hbB : b ≤ B) (ε : PosReal)
    (lanes : Finset Lane) (n : ℕ) :
    ∀ (cars : Lane → Finset Car) (u : Accel) (x v : Car → ℝ) (t : ℝ),
      (∀ i ∈ lanes.biUnion cars, 0 ≤ v i) →
      ((lanes.biUnion cars).filter (fun i => 0 < v i)).card ≤ n →
      ∃ y ∈ SetM.run ((ghcTimed A b B hbB ε lanes).program ⟨cars, u, (x, v), t⟩),
        t + ε ≤ y.time := by
  have hB : 0 < B := hb.trans_le hbB
  let m := ghcTimed A b B hbB ε lanes
  -- Where no moving car would stop within a period, one braking cycle lasts a full period.
  have hFull : ∀ (cars : Lane → Finset Car) (u : Accel) (x v : Car → ℝ) (t : ℝ),
      (∀ i ∈ lanes.biUnion cars, 0 ≤ v i) →
      (∀ i ∈ lanes.biUnion cars, 0 < v i → B * ε ≤ v i) →
      ∃ y ∈ SetM.run (m.program ⟨cars, u, (x, v), t⟩), t + ε ≤ y.time :=
    fun cars u x v t hDom hStops => ⟨_, m.mem_program_step (m.mem_program_self _)
      (ghcTimed_brake_step A b B hb hbB ε lanes cars u x v t ε hDom ε.2.le le_rfl hStops),
      le_rfl⟩
  induction n with
  | zero =>
    intro cars u x v t hDom hCard
    refine hFull cars u x v t hDom fun i hi hv => absurd hCard ?_
    exact Nat.not_le.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hv⟩⟩)
  | succ n ih =>
    intro cars u x v t hDom hCard
    by_cases hLong : ∀ i ∈ lanes.biUnion cars, 0 < v i → B * ε ≤ v i
    · exact hFull cars u x v t hDom hLong
    -- Some moving car stops within a period: brake until the slowest one stops.
    push Not at hLong
    obtain ⟨i₀, hi₀, hvi₀, hShort⟩ := hLong
    let moving := (lanes.biUnion cars).filter (fun i => 0 < v i)
    obtain ⟨j, hj, hMin⟩ := moving.exists_min_image v ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hvi₀⟩⟩
    obtain ⟨-, hvj⟩ := Finset.mem_filter.mp hj
    have hvj₀ : v j ≤ v i₀ := hMin i₀ (Finset.mem_filter.mpr ⟨hi₀, hvi₀⟩)
    let d := v j / B
    have hBd : B * d = v j := mul_div_cancel₀ _ hB.ne'
    have hd : 0 ≤ d := (div_pos hvj hB).le
    have hdε : d ≤ ε := (div_le_iff₀' hB).mpr (by linarith)
    have hStep := ghcTimed_brake_step A b B hb hbB ε lanes cars u x v t d hDom hd hdε
      fun i hi hv => hBd ▸ hMin i (Finset.mem_filter.mpr ⟨hi, hv⟩)
    set a : Accel := fun i => if i ∈ lanes.biUnion cars ∧ 0 < v i then -B else 0
    have hDom' := m.step_domain _ _ hStep
    -- After the cycle the moving cars are among the moving ones before, without `j`.
    have hFewer : ((lanes.biUnion cars).filter (fun i => 0 < v i + a i * d)) ⊆ moving.erase j := by
      intro i hi
      obtain ⟨hiAct, hvi'⟩ := Finset.mem_filter.mp hi
      by_cases hv : 0 < v i
      · refine Finset.mem_erase.mpr ⟨fun hij => ?_, Finset.mem_filter.mpr ⟨hiAct, hv⟩⟩
        subst hij
        rw [show a i = -B from ite_eq_left ⟨hiAct, hv⟩] at hvi'
        linarith
      · rw [show a i = 0 from ite_eq_right fun h => hv h.2, zero_mul, add_zero] at hvi'
        exact absurd hvi' hv
    have hCard' : ((lanes.biUnion cars).filter (fun i => 0 < v i + a i * d)).card ≤ n := by
      have hMoving : moving.card ≤ n + 1 := hCard
      have := Finset.card_le_card hFewer
      rw [Finset.card_erase_of_mem hj] at this
      omega
    obtain ⟨z, hz, hTime⟩ := ih cars a _ _ (t + d) hDom' hCard'
    exact ⟨z, m.mem_program_trans (m.mem_program_step (m.mem_program_self _) hStep) hz,
      by linarith⟩

/-- From a safe highway, whatever the environment and the controller decide, the run can go on
past every time: the environment keeps every lane safe, so every car it admits drives forward
and every decision can be carried out, and from every state of the domain some run gains a full
period (`ghcTimed_gain`): if the population stays, moving cars brake and stopped cars stay
stopped, a full period passes within one cycle more than there are moving cars. -/
theorem ghcTimed_continues (A b B : ℝ) (hb : 0 < b) (hbB : b ≤ B) (ε : PosReal)
    (lanes : Finset Lane) :
    ∀ x, GhcSafe b B lanes x.context x.state → (ghcTimed A b B hbB ε lanes).Continues x := by
  rintro ⟨cars, u, ⟨x, v⟩, t⟩ hSafe
  refine (ghcTimed A b B hbB ε lanes).continues_of_uniform ε.2
    (fun ⟨cars, u, ⟨x, v⟩, t⟩ hDom => ghcTimed_gain A b B hb hbB ε lanes _ cars u x v t hDom le_rfl)
    fun cars' hUpd _ _ i hi => ?_
  obtain ⟨l, hl, hil⟩ := Finset.mem_biUnion.mp hi
  exact (ghcUpdate_preserves_ghcSafe hb hbB hSafe hUpd l hl).1 i hil

/-! ### The verified claim -/

/-- Global highway control, verified with every lane safe as precondition and postcondition:
- `safe`: every run from a safe highway keeps every lane safe (`ghcTimed_safe`);
- `continues`: whatever is decided on such a run, it can go on past every time
  (`ghcTimed_continues`);
- `nontrivial`: an empty highway is safe, and a car driving backwards in some lane is not. -/
theorem ghcTimed_verified (A b B : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) (ε : PosReal)
    {lanes : Finset Lane} (hLanes : lanes.Nonempty) :
    (ghcTimed A b B hbB ε lanes).Verified
      (fun x => GhcSafe b B lanes x.context x.state)
      (fun x => GhcSafe b B lanes x.context x.state) where
  safe := ghcTimed_safe A b B hA hb hbB ε lanes
  continues x hx y hy :=
    ghcTimed_continues A b B hb hbB ε lanes y (ghcTimed_safe A b B hA hb hbB ε lanes x hx y hy)
  nontrivial := by
    obtain ⟨l, hl⟩ := hLanes
    refine ⟨⟨fun _ => ∅, fun _ => 0, (fun _ => 0, fun _ => 0), 0⟩,
      ⟨fun _ => {0}, fun _ => 0, (fun _ => 0, fun _ => -1), 0⟩, ?_, fun h => ?_⟩
    · intro l _
      exact ⟨by simp, by simp, by simp⟩
    · have := (h l hl).1 0 (Finset.mem_singleton_self 0)
      norm_num at this

end Proofs

end CPSLib.Ghc
