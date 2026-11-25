import CPSLib.Stdlib.Triggered
import CPSLib.Stdlib.TriggeredLiveness
import CPSLib.Tactic.Triggered
import CPSLib.Examples.FM11.Proof

/-!
# Global Highway Control (FM11) — Event-Triggered and Time-Triggered Refinement

Each iteration updates lane memberships, chooses accelerations, and evolves the active cars.

1. `ghcUpdate` deletes cars and then admits new cars using the current positions and velocities.
2. `ghcController` chooses one acceleration per active car that every lane it occupies allows.
3. The `ParamPlant` evolves `(x, v)` for the cars in the updated lane memberships, which are held
   fixed during the evolution.

Both models share the population update and plant. The event model uses the current safe-following
guard and evolves within either the event region or its closed complement. The timed model uses
the response-time guard `Safe_ε` and limits the evolution by `maxDelay`.

`ghcRegions` defines a closed event region that allows equal positions. The refinement theorem
`ghcTimed_refines_ghcEvent` starts from `GhcSafe`, which requires nonnegative velocities,
distinct positions within each lane, and safe following. Its proof reuses the FM11 deletion,
creation, and lane-motion proofs.
-/

namespace FM11.GhcEventTime

open CPSLib CPSLib.Refinement FM11 Std.WP

abbrev ODEVars := (Car → ℝ) × (Car → ℝ)
abbrev Control := Car → ℝ
abbrev Qode := Set Car × (ODEVars → ODEVars)

/-- Multi-lane highway plant parameterized by `cars : Lane → Finset Car`, evolving all active
cars in `lanes.biUnion cars` with `x' = v`, `v' = a`. -/
def ghcPlant (lanes : Finset Lane) : ParamPlant (Lane → Finset Car) ODEVars Control Qode where
  dynamics cars a := ((lanes.biUnion cars : Set Car), fun (_, v) => (v, a))
  domain cars := fun (_, v) => ∀ i ∈ lanes.biUnion cars, 0 ≤ v i

/-- Closed event regions for GHC: every lane maintains pairwise weak stopping-distance order.
Both `closed_event` and `outside_covers` are discharged automatically. -/
def ghcRegions (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car) :
    EventRegions ODEVars where
  eventRegion := fun (x, v) =>
    ∀ l ∈ lanes, ∀ i ∈ cars l, ∀ j ∈ cars l,
      x j ≤ x i ∨ x i + v i ^ 2 / (2 * b) ≤ x j + v j ^ 2 / (2 * B)

/-- Discrete population update before each control cycle: lane-wise deletion then creation. -/
def ghcUpdate (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car)
    (x v : Car → ℝ) : SetM (Lane → Finset Car) := do
  let cars ← delete_l lanes cars
  create_l lanes cars b B x v

/-- Multi-lane safety invariant: every lane in `lanes` is `LaneSafe`. -/
def GhcSafe (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car) : ODEVars → Prop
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
    (cars : Lane → Finset Car) (x v : Car → ℝ) : SetM Control := do
  let mut a_res : Control := fun _ => 0
  for i in (lanes.biUnion cars).toList do
    let ai ← choose ℝ
    for l in lanes.toList do
      if i ∈ cars l then
        ensure (ai ∈ SetM.run (ghcCtrlCar A b B guard (cars l) i x v))
    a_res := Function.update a_res i ai
  return a_res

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

private theorem ghcController_nonempty {A b B : ℝ} (hbB : b ≤ B)
    {lanes : Finset Lane} {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop}
    {cars : Lane → Finset Car} {x v : Car → ℝ} :
    (SetM.run (ghcController A b B lanes guard cars x v)).Nonempty := by
  suffices h : ∀ (is : List Car) (init : Control),
      (SetM.run (ForIn.forIn is init (fun i a_res => do
        let ai ← choose ℝ
        for l in lanes.toList do
          if i ∈ cars l then
            ensure (ai ∈ SetM.run (ghcCtrlCar A b B guard (cars l) i x v))
        return ForInStep.yield (Function.update a_res i ai)))).Nonempty by
    simpa only [ghcController, bind_assoc, bind_pure, pure_bind]
      using h (lanes.biUnion cars).toList (fun _ => 0)
  intro is
  induction is with
  | nil => intro init; exact ⟨init, Set.mem_singleton init⟩
  | cons i is ih =>
    intro init
    obtain ⟨a_fin, ha_fin⟩ := ih (Function.update init i (-B))
    refine ⟨a_fin, ?_⟩
    simp only [List.forIn_cons, bind_assoc, pure_bind, mem_run_bind, mem_run_choose, true_and]
    refine ⟨-B, PUnit.unit, ?_, ha_fin⟩
    rw [forIn_lanes_iff]
    intro _ _ _
    exact mem_ghcCtrlCar_iff.mpr (Or.inl ⟨le_rfl, neg_le_neg hbB⟩)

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

private theorem ghcUpdate_mem_self {b B : ℝ} {lanes : Finset Lane}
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

/-- Event-triggered GHC model. -/
def ghcEvent (A b B : ℝ) (lanes : Finset Lane) : ParamEventModel (ghcPlant lanes) where
  regions := ghcRegions b B lanes
  update := fun cars (x, v) => ghcUpdate b B lanes cars x v
  controller := fun cars (x, v) =>
    ghcController A b B lanes (fun x v i k => i.IsBehind k b B x v) cars x v
  bounds := 0 ≤ A ∧ 0 < b ∧ b ≤ B
  updateTotal := fun _ cars (_, _) hDom => ⟨cars, ghcUpdate_mem_self, hDom⟩
  total := fun ⟨_, _, hbB⟩ _ (_, _) _ => ghcController_nonempty hbB

#show_hp ghcEvent

/-- Time-triggered GHC model with reaction delay `maxDelay`. -/
def ghcTimed (A b B : ℝ) (maxDelay : PosReal) (lanes : Finset Lane) :
    ParamTimedModel (ghcPlant lanes) where
  maxDelay := maxDelay
  update := fun cars (x, v) => ghcUpdate b B lanes cars x v
  controller := fun ε cars (x, v) => ghcController A b B lanes (Safe_ε A b B ε) cars x v
  bounds := 0 ≤ A ∧ 0 < b ∧ b ≤ B
  updateTotal := fun _ cars (_, _) hDom => ⟨cars, ghcUpdate_mem_self, hDom⟩
  total := fun ⟨_, _, hbB⟩ _ (_, _) _ => ghcController_nonempty hbB

#show_hp ghcTimed

/-! ### Refinement proof (`ghcTimed ≤ ghcEvent`) -/

private theorem ghcUpdate_preserves_ghcSafe {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    {lanes : Finset Lane} {cars cars' : Lane → Finset Car} {x v : Car → ℝ}
    (hSafe : GhcSafe b B lanes cars (x, v))
    (hUpd : cars' ∈ SetM.run (ghcUpdate b B lanes cars x v)) :
    GhcSafe b B lanes cars' (x, v) := by
  simp only [ghcUpdate, mem_run_bind] at hUpd
  obtain ⟨cars₁, hDel, hCre⟩ := hUpd
  have hSafe₁ := (delete_l'.spec lanes cars b B x v).le_wp ⟨⟨hb, hbB⟩, hSafe⟩ cars₁ hDel
  exact (create_l'.spec lanes cars₁ b B x v).le_wp ⟨⟨hb, hbB⟩, hSafe₁⟩ cars' hCre

private theorem forIn_list_mono {α β : Type} (xs : List α)
    {f g : α → β → SetM (ForInStep β)}
    (h : ∀ x ∈ xs, ∀ b, SetM.run (f x b) ⊆ SetM.run (g x b)) :
    ∀ init, SetM.run (ForIn.forIn xs init f) ⊆ SetM.run (ForIn.forIn xs init g) := by
  induction xs with
  | nil => intro init; exact Set.Subset.rfl
  | cons x xs ih =>
    intro init res hRes
    simp only [List.forIn_cons, mem_run_bind] at hRes ⊢
    obtain ⟨step, hStep, hCont⟩ := hRes
    refine ⟨step, h x List.mem_cons_self init hStep, ?_⟩
    cases step with
    | done b => exact hCont
    | yield b => exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) b hCont

private theorem ghcController_mono {A b B : ℝ} {lanes : Finset Lane}
    {g₁ g₂ : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop}
    {cars : Lane → Finset Car} {x v : Car → ℝ}
    (hGuard : ∀ l ∈ lanes, ∀ i ∈ cars l, ∀ k, k.IsLeaderOf i (cars l) x →
      g₁ x v i k → g₂ x v i k) :
    SetM.run (ghcController A b B lanes g₁ cars x v) ⊆
      SetM.run (ghcController A b B lanes g₂ cars x v) := by
  intro a ha
  unfold ghcController at ha ⊢
  simp only [bind_pure] at ha ⊢
  refine forIn_list_mono (lanes.biUnion cars).toList (fun i _ a_res step hStep => ?_) _ ha
  simp only [mem_run_bind, mem_run_choose, mem_run_pure, true_and] at hStep ⊢
  obtain ⟨ai, u, hu, hEq⟩ := hStep
  refine ⟨ai, u, ?_, hEq⟩
  refine forIn_list_mono lanes.toList (fun l hl _ u' hu' => ?_) _ hu
  split_ifs at hu' ⊢ with hi
  · simp only [mem_run_bind, mem_run_ensure, mem_run_pure] at hu' ⊢
    obtain ⟨w, hCtrl, hRet⟩ := hu'
    refine ⟨w, ?_, hRet⟩
    rw [mem_ghcCtrlCar_iff] at hCtrl ⊢
    rcases hCtrl with hBrake | ⟨k, hLead, hG, hAcc⟩ | hStop
    · exact Or.inl hBrake
    · exact Or.inr (Or.inl ⟨k, hLead, hGuard l (Finset.mem_toList.mp hl) i hi k hLead hG, hAcc⟩)
    · exact Or.inr (Or.inr hStop)
  · exact hu'

private theorem ghcController_choice {A b B ε : ℝ} {lanes : Finset Lane}
    {cars : Lane → Finset Car} {x v : Car → ℝ} {a : Control}
    (ha : a ∈ SetM.run (ghcController A b B lanes (Safe_ε A b B ε) cars x v)) :
    ∀ i ∈ lanes.biUnion cars, ∀ l ∈ lanes, i ∈ cars l →
      CarChoice A b B ε (cars l) i x v (a i) := by
  let body (i : Car) (a_res : Control) : SetM (ForInStep Control) := do
    let ai ← choose ℝ
    for l in lanes.toList do
      if i ∈ cars l then
        ensure (ai ∈ SetM.run (ghcCtrlCar A b B (Safe_ε A b B ε) (cars l) i x v))
    return ForInStep.yield (Function.update a_res i ai)
  suffices h : ∀ (is : List Car) (init a_fin : Control),
      a_fin ∈ SetM.run (ForIn.forIn is init body) →
      (∀ i ∈ is, ∀ l ∈ lanes, i ∈ cars l → CarChoice A b B ε (cars l) i x v (a_fin i)) ∧
      (∀ j, j ∉ is → a_fin j = init j) by
    intro i hi
    have ha' : a ∈ SetM.run (ForIn.forIn (lanes.biUnion cars).toList (fun _ => 0) body) := by
      simpa only [ghcController, body, bind_assoc, bind_pure, pure_bind] using ha
    exact (h _ _ _ ha').1 i (Finset.mem_toList.mpr hi)
  intro is
  induction is with
  | nil =>
    intro init a_fin ha_fin
    have hEq := Set.mem_singleton_iff.mp ha_fin
    subst hEq
    exact ⟨fun _ hi => (by cases hi), fun _ _ => rfl⟩
  | cons i is ih =>
    intro init a_fin ha_fin
    simp only [List.forIn_cons, body, bind_assoc, pure_bind, mem_run_bind, mem_run_choose, true_and]
      at ha_fin
    obtain ⟨ai, u, hu, hRest⟩ := ha_fin
    rw [forIn_lanes_iff] at hu
    obtain ⟨hTailChoice, hTailUnchanged⟩ := ih (Function.update init i ai) a_fin hRest
    constructor
    · intro j hj l hl hjl
      by_cases hInTail : j ∈ is
      · exact hTailChoice j hInTail l hl hjl
      · have hjeq : j = i := (List.mem_cons.mp hj).resolve_right hInTail
        subst hjeq
        rw [hTailUnchanged j hInTail, Function.update_self]
        rcases mem_ghcCtrlCar_iff.mp (hu l (Finset.mem_toList.mpr hl) hjl) with
          hBrake | ⟨k, hLead, hSafe, hAcc⟩ | hStop
        · exact Or.inl hBrake
        · exact Or.inr (Or.inl ⟨k, hLead.2.1, hLead, hSafe, hAcc⟩)
        · exact Or.inr (Or.inr hStop)
    · intro j hj
      have hNotI : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
      have hNotTail : j ∉ is := fun h => hj (List.mem_cons_of_mem i h)
      rw [hTailUnchanged j hNotTail, Function.update_of_ne hNotI]

private theorem ghcTimedFlow_preserves_ghcSafe {A b B : ℝ}
    (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) {maxDelay : PosReal} {lanes : Finset Lane}
    {cars : Lane → Finset Car} {st : ODEVars} {a : Control}
    (hSafe : GhcSafe b B lanes cars st)
    (ha : a ∈ SetM.run ((ghcTimed A b B maxDelay lanes).controller maxDelay cars st)) :
    (ghcPlant lanes).StaysIn (GhcSafe b B lanes cars) maxDelay cars st a := by
  rcases st with ⟨x, v⟩
  rintro ⟨⟨x₀, v₀⟩, t₀⟩ ⟨hEqSt, rfl⟩ ⟨⟨x₁, v₁⟩, t₁⟩ hEvol
  rcases Prod.mk.inj hEqSt with ⟨hX0, hV0⟩
  subst hX0 hV0
  unfold evolve evolveSemantic at hEvol
  change ((x₁, v₁), t₁) ∈
    ⋃ dur ∈ {d : ℝ | 0 ≤ d},
      ⋃ traj ∈ {path : ℝ → ODEVars × ℝ |
        IsEvolution path (Evolvable.denotation ((ghcPlant lanes).dynamics cars a, timeODE))
          (fun (s, t) => t ≤ (maxDelay : ℝ) ∧ (ghcPlant lanes).domain cars s)
          ((x₀, v₀), 0) dur},
        ({traj dur} : Set (ODEVars × ℝ)) at hEvol
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hEvol
  obtain ⟨dur, hDur, traj, ⟨hTraj0, hTrajDom, hQode, hClock⟩, hTrajEnd⟩ := hEvol
  -- Lift the `(x, v)` trajectory with fixed `a` into `FM11.dyn`'s `(x, v, a)` trajectory.
  let active := lanes.biUnion cars
  let trajXva : ℝ → xva × ℝ := fun t => (((traj t).1.1, (traj t).1.2, a), (traj t).2)
  have hXvaEvol : IsEvolution trajXva
      (Evolvable.denotation (motion active, time))
      (domain (maxDelay : ℝ) active) ((x₀, v₀, a), 0) dur := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [trajXva, hTraj0]
    · intro t ht
      exact ⟨(hTrajDom t ht).2, (hTrajDom t ht).1⟩
    · intro t ht
      have hQ := hQode t ht
      exact ⟨hQ.1, hQ.2, fun i _ => hasDerivWithinAt_const t (Set.Icc 0 dur) (a i)⟩
    · exact hClock
  have hDynMem : (x₁, v₁, a) ∈ SetM.run (dyn (maxDelay : ℝ) active x₀ v₀ a) := by
    unfold dyn
    simp only [mem_run_bind, mem_run_pure]
    refine ⟨((x₁, v₁, a), t₁), ?_, rfl⟩
    have hEnd : trajXva dur = ((x₁, v₁, a), t₁) := by
      simp only [trajXva, ← hTrajEnd]
    rw [← hEnd]
    exact SemanticODE.mem_evolveSemantic _ _ _ dur trajXva hDur hXvaEvol
  intro l hl
  have hChoice : ∀ i ∈ cars l, CarChoice A b B maxDelay (cars l) i x₀ v₀ (a i) := by
    intro i hi
    exact ghcController_choice ha i (Finset.mem_biUnion.mpr ⟨l, hl, hi⟩) l hl hi
  exact (dyn_laneSafe active (cars l) (Finset.subset_biUnion_of_mem cars hl)
      A b B maxDelay x₀ v₀ a).le_wp
    ⟨⟨hA, hb, hbB, maxDelay.2⟩, hSafe l hl, hChoice⟩ (x₁, v₁, a) hDynMem

/-- Time-triggered GHC refines event-triggered GHC from any multi-lane safe state. -/
theorem ghcTimed_refines_ghcEvent (A b B : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (maxDelay : PosReal) (lanes : Finset Lane) (cars : Lane → Finset Car) (st : ODEVars)
    (hSafe : GhcSafe b B lanes cars st) :
    SetM.run ((ghcTimed A b B maxDelay lanes).program cars st) ⊆
      SetM.run ((ghcEvent A b B lanes).program cars st) := by
  refine (ghcTimed A b B maxDelay lanes).refines_event (ghcEvent A b B lanes)
    (invariant := GhcSafe b B lanes)
    cars st default 0 hSafe ?_ ?_ ?_ ?_ ?_
  · rintro cars' ⟨x, v⟩ hInv l hl i hi j hj
    by_cases hij : x i ≤ x j
    · by_cases heq : i = j
      · subst heq; exact Or.inl le_rfl
      · have hBeh := laneSafe_pairwise (cars' l) b B hb hbB x v (hInv l hl) i hi j hj hij
        exact Or.inr (hBeh.2 heq).2.1.le
    · exact Or.inl (le_of_not_ge hij)
  · controller_refines
  · rintro _ ⟨x, v⟩ hInv _ hUpd
    exact ghcUpdate_preserves_ghcSafe hb hbB hInv hUpd
  · rintro cars' ⟨x, v⟩ _ hInv
    exact ghcController_mono fun l hl i hi k hLead _ => (hInv l hl).2.2 i hi k hLead.2.1 hLead
  · intro _ _ _ _ hInv ha
    exact ghcTimedFlow_preserves_ghcSafe hA hb hbB hInv ha

/-! ### Positive-time progress (`HasProgress`) -/

private theorem ghcController_mem_stopOrBrake {A b B : ℝ} (hbB : b ≤ B)
    {lanes : Finset Lane} {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop}
    {cars : Lane → Finset Car} {x v : Car → ℝ} :
    ∃ a ∈ SetM.run (ghcController A b B lanes guard cars x v),
      ∀ i ∈ lanes.biUnion cars, a i = if v i = 0 then 0 else -B := by
  let aTarget : Car → ℝ := fun i => if v i = 0 then 0 else -B
  suffices h : ∀ (is : List Car) (init : Control),
      ∃ a_fin ∈ SetM.run (ForIn.forIn is init (fun i a_res => do
        let ai ← choose ℝ
        for l in lanes.toList do
          if i ∈ cars l then
            ensure (ai ∈ SetM.run (ghcCtrlCar A b B guard (cars l) i x v))
        return ForInStep.yield (Function.update a_res i ai))),
      (∀ i ∈ is, a_fin i = aTarget i) ∧ (∀ j, j ∉ is → a_fin j = init j) by
    obtain ⟨a, ha, hAct, _⟩ := h (lanes.biUnion cars).toList (fun _ => 0)
    refine ⟨a, ?_, fun i hi => hAct i (Finset.mem_toList.mpr hi)⟩
    simpa only [ghcController, bind_assoc, bind_pure, pure_bind] using ha
  intro is
  induction is with
  | nil =>
    intro init
    exact ⟨init, Set.mem_singleton init, fun _ hi => (by cases hi), fun _ _ => rfl⟩
  | cons i is ih =>
    intro init
    obtain ⟨a_fin, ha_fin, hTail, hOut⟩ := ih (Function.update init i (aTarget i))
    refine ⟨a_fin, ?_, ?_, ?_⟩
    · simp only [List.forIn_cons, bind_assoc, pure_bind, mem_run_bind, mem_run_choose, true_and]
      refine ⟨aTarget i, PUnit.unit, ?_, ha_fin⟩
      rw [forIn_lanes_iff]
      intro _ _ _
      rw [mem_ghcCtrlCar_iff]
      dsimp only [aTarget]
      split_ifs with hv
      · exact Or.inr (Or.inr ⟨hv, rfl⟩)
      · exact Or.inl ⟨le_rfl, neg_le_neg hbB⟩
    · intro j hj
      by_cases hInTail : j ∈ is
      · exact hTail j hInTail
      · have hEq : j = i := (List.mem_cons.mp hj).resolve_right hInTail
        subst hEq
        rw [hOut j hInTail, Function.update_self]
    · intro j hj
      have hNotI : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
      have hNotTail : j ∉ is := fun h => hj (List.mem_cons_of_mem i h)
      rw [hOut j hNotTail, Function.update_of_ne hNotI]

/-- Opt-in non-Zeno liveness: `ghcTimed` always admits a strictly positive evolution duration
(stopped cars keep `a = 0`, moving cars brake at `-B` for at most `min (v_i / B)`). -/
theorem ghcTimed_hasProgress (A b B : ℝ) (maxDelay : PosReal) (lanes : Finset Lane) :
    (ghcTimed A b B maxDelay lanes).HasProgress := by
  rintro ⟨_, hb, hbB⟩ cars ⟨x, v⟩ hDom
  have hB : 0 < B := lt_of_lt_of_le hb hbB
  obtain ⟨a, ha, haEq⟩ := ghcController_mem_stopOrBrake hbB
    (A := A) (lanes := lanes) (guard := Safe_ε A b B maxDelay) (cars := cars) (x := x) (v := v)
  let active := lanes.biUnion cars
  let moving := active.filter (fun i => 0 < v i)
  have hDur : ∃ d : ℝ, 0 < d ∧ d ≤ maxDelay ∧
      ∀ i ∈ active, ∀ t ∈ Set.Icc 0 d, 0 ≤ v i + a i * t := by
    by_cases hMov : moving.Nonempty
    · obtain ⟨j, hj, hMin⟩ := moving.exists_min_image v hMov
      have hvj : 0 < v j := (Finset.mem_filter.mp hj).2
      refine ⟨min (maxDelay : ℝ) (v j / B), lt_min maxDelay.2 (div_pos hvj hB), min_le_left _ _, ?_⟩
      intro i hi t ht
      rw [haEq i hi]
      split_ifs with hv0
      · rw [hv0, zero_mul, add_zero]
      · have hvi : 0 < v i := lt_of_le_of_ne (hDom i hi) (Ne.symm hv0)
        have hMinI : v j ≤ v i := hMin i (Finset.mem_filter.mpr ⟨hi, hvi⟩)
        have htLe : t ≤ v j / B := ht.2.trans (min_le_right _ _)
        have hMul : t * B ≤ v j := (le_div_iff₀ hB).mp htLe
        linarith
    · refine ⟨maxDelay, maxDelay.2, le_rfl, ?_⟩
      intro i hi t _
      rw [haEq i hi]
      have hNotPos : ¬ (0 < v i) := fun hPos => hMov ⟨i, Finset.mem_filter.mpr ⟨hi, hPos⟩⟩
      have hv0 : v i = 0 := le_antisymm (le_of_not_gt hNotPos) (hDom i hi)
      simp only [hv0, ↓reduceIte, zero_mul, add_zero, le_rfl]
  obtain ⟨d, hdPos, hdLe, hNonneg⟩ := hDur
  let traj : ℝ → ODEVars := fun t =>
    (fun i => x i + v i * t + a i * t ^ 2 / 2, fun i => v i + a i * t)
  refine ⟨cars, ghcUpdate_mem_self, a, ha, d, hdPos, hdLe, traj, ?_, ?_, ?_⟩
  · ext i <;> simp [traj]
  · intro t ht i hi
    exact hNonneg i hi t ht
  · intro t _
    refine ⟨fun i _ => ?_, fun i _ => ?_⟩
    · have hDx : HasDerivAt (fun s : ℝ => x i + v i * s + a i * s ^ 2 / 2) (v i + a i * t) t := by
        have h1 : HasDerivAt (fun s : ℝ => x i + v i * s) (v i) t := by
          simpa using ((hasDerivAt_id t).const_mul (v i)).const_add (x i)
        have h2 : HasDerivAt (fun s : ℝ => a i * s ^ 2 / 2) (a i * t) t := by
          have hSq := ((hasDerivAt_pow 2 t).const_mul (a i)).div_const (2 : ℝ)
          convert hSq using 1
          ring
        exact h1.add h2
      exact hDx.hasDerivWithinAt
    · have hDv : HasDerivAt (fun s : ℝ => v i + a i * s) (a i) t := by
        simpa using ((hasDerivAt_id t).const_mul (a i)).const_add (v i)
      exact hDv.hasDerivWithinAt

/-! ### Certified highway programs (`certify_event` / `certify_timed`) -/

/-- Event-triggered GHC with lane membership updated before every control decision. -/
def ghcEventHP (A b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car)
    (x v : Car → ℝ) : SetM ((Lane → Finset Car) × ODEVars × Control × ℝ) := do
  let plant := ghcPlant lanes
  let mut (cars, st, a, t) := (cars, (x, v), (default : Control), (0 : ℝ))
  let n ← choose ℕ
  for _ in [:n] do
    let (x, v) := st
    cars ← ghcUpdate b B lanes cars x v
    a ← ghcController A b B lanes (fun x v i l => i.IsBehind l b B x v) cars x v
    let regions := ghcRegions b B lanes cars
    (st, t) ← evolve (plant.dynamics cars a, timeODE)
                     (fun (st, _) => regions.eventRegion st ∧ plant.domain cars st) (st, 0)
              <|> evolve (plant.dynamics cars a, timeODE)
                     (fun (st, _) => regions.outsideRegion st ∧ plant.domain cars st) (st, 0)
  return (cars, st, a, t)

certify_event ghcEventHP (bounds := 0 ≤ A ∧ 0 < b ∧ b ≤ B) where
  update_total := by
    intro _ cars ⟨x, v⟩ hDom
    exact ⟨cars, ghcUpdate_mem_self, hDom⟩
  total := by
    rintro ⟨_, _, hbB⟩ _ ⟨_, _⟩ _
    exact ghcController_nonempty hbB

#show_model ghcEventHP

/-- Time-triggered GHC with the same population update and a bounded evolution. -/
def ghcTimedHP (A b B : ℝ) (maxDelay : PosReal) (lanes : Finset Lane)
    (cars : Lane → Finset Car) (x v : Car → ℝ) :
    SetM ((Lane → Finset Car) × ODEVars × Control × ℝ) := do
  let plant := ghcPlant lanes
  let mut (cars, st, a, t) := (cars, (x, v), (default : Control), (0 : ℝ))
  let n ← choose ℕ
  for _ in [:n] do
    let (x, v) := st
    cars ← ghcUpdate b B lanes cars x v
    a ← ghcController A b B lanes (Safe_ε A b B maxDelay) cars x v
    (st, t) ← evolve (plant.dynamics cars a, timeODE)
                     (fun (st, t) => t ≤ maxDelay ∧ plant.domain cars st) (st, 0)
  return (cars, st, a, t)

certify_timed ghcTimedHP (bounds := 0 ≤ A ∧ 0 < b ∧ b ≤ B) where
  update_total := by
    intro _ cars ⟨x, v⟩ hDom
    exact ⟨cars, ghcUpdate_mem_self, hDom⟩
  total := by
    rintro ⟨_, _, hbB⟩ _ ⟨_, _⟩ _
    exact ghcController_nonempty hbB

#show_model ghcTimedHP

/-- The decorated timed program refines the decorated event program from a safe highway state. -/
theorem ghcTimedHP_refines_ghcEventHP (A b B : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (maxDelay : PosReal) (lanes : Finset Lane) (cars : Lane → Finset Car) (x v : Car → ℝ)
    (hSafe : GhcSafe b B lanes cars (x, v)) :
    SetM.run (ghcTimedHP A b B maxDelay lanes cars x v) ⊆
      SetM.run (ghcEventHP A b B lanes cars x v) := by
  rw [ghcTimedHP.eq_program, ghcEventHP.eq_program]
  exact ghcTimed_refines_ghcEvent A b B hA hb hbB maxDelay lanes cars (x, v) hSafe

end FM11.GhcEventTime
