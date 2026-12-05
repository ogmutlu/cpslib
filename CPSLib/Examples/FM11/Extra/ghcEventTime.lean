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
  `SimpleTimeTriggeredModel.refines_event` with two more. Progress is `ghcTimed_hasProgress`.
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

/-! ### Progress -/

/-- Time-triggered GHC has no time-lock: stopped cars stay stopped and moving cars brake. The
witness command is written down directly and checked with `mem_ghcController`. -/
theorem ghcTimed_hasProgress (A b B : ℝ) (hb : 0 < b) (hbB : b ≤ B) (ε : PosReal)
    (lanes : Finset Lane) :
    ∀ x, (ghcPlant lanes).domain x.context x.state →
      (ghcTimed A b B hbB ε lanes).HasProgress x := by
  classical
  apply SimpleTimeTriggeredModel.hasProgress_of_evolution
  rintro cars u ⟨x, v⟩ _ hDom
  have hB : 0 < B := lt_of_lt_of_le hb hbB
  let active := lanes.biUnion cars
  let a : Accel := fun i => if i ∈ active then (if v i = 0 then 0 else -B) else 0
  have haEq : ∀ i ∈ active, a i = if v i = 0 then 0 else -B := fun i hi => by simp [a, hi]
  let moving := active.filter (fun i => 0 < v i)
  have hDur : ∃ d : ℝ, 0 < d ∧ d ≤ ε ∧
      ∀ i ∈ active, ∀ t ∈ Set.Icc 0 d, 0 ≤ v i + a i * t := by
    by_cases hMov : moving.Nonempty
    · obtain ⟨j, hj, hMin⟩ := moving.exists_min_image v hMov
      have hvj : 0 < v j := (Finset.mem_filter.mp hj).2
      refine ⟨min (ε : ℝ) (v j / B), lt_min ε.2 (div_pos hvj hB), min_le_left _ _, ?_⟩
      intro i hi t ht
      rw [haEq i hi]
      split_ifs with hv0
      · rw [hv0, zero_mul, add_zero]
      · have hvi : 0 < v i := lt_of_le_of_ne (hDom i hi) (Ne.symm hv0)
        have hMinI : v j ≤ v i := hMin i (Finset.mem_filter.mpr ⟨hi, hvi⟩)
        have htLe : t ≤ v j / B := ht.2.trans (min_le_right _ _)
        have hMul : t * B ≤ v j := (le_div_iff₀ hB).mp htLe
        linarith
    · refine ⟨ε, ε.2, le_rfl, ?_⟩
      intro i hi t _
      rw [haEq i hi]
      have hNotPos : ¬ (0 < v i) := fun hPos => hMov ⟨i, Finset.mem_filter.mpr ⟨hi, hPos⟩⟩
      have hv0 : v i = 0 := le_antisymm (le_of_not_gt hNotPos) (hDom i hi)
      simp only [hv0, ↓reduceIte, zero_mul, add_zero, le_rfl]
  obtain ⟨d, hdPos, hdLe, hNonneg⟩ := hDur
  refine ⟨cars, ghcUpdate_mem_self, a, ?_, d, hdPos, hdLe,
    _, constantAcceleration_evolution _ a x v _ d
      fun t ht i hi => hNonneg i hi t ht⟩
  change a ∈ SetM.run (ghcController A b B lanes (Safe_ε A b B ε) cars x v)
  refine mem_ghcController.mpr
    ⟨fun i hi l _ _ => ?_, fun i hi => by simp only [a, active, hi, ite_false]⟩
  rw [haEq i hi]
  split_ifs with hv
  · exact mem_ghcCtrlCar_iff.mpr (Or.inr (Or.inr ⟨hv, rfl⟩))
  · exact mem_ghcCtrlCar_iff.mpr (Or.inl ⟨le_rfl, neg_le_neg hbB⟩)

end Proofs

end CPSLib.Ghc
