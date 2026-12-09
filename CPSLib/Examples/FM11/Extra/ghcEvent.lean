import CPSLib.Examples.FM11.Structured.Proof

/-!
# Highway Car Control Case Study (FM11): event-triggered global highway control

Global highway control as an event-triggered model, `ghcEvent`: the controller is asked whenever
two cars of a lane are about to lose their stopping-distance order, instead of at least every `ε`.
Its guard for accelerating is that the car is safely behind its leader (`IsBehind`), not FM11's
response-time test. The time-triggered model `Structured.ghc` refines it from every safe highway
(`ghc_refines_ghcEvent`): its runs from a safe highway are runs of the event-triggered model.
-/

noncomputable section

open CPSLib Std.WP

namespace FM11.Structured

/-! ## What the controllers may command

The refinement compares two controllers, so it needs what `ctrlCar` may command exactly, and that
`ghcController` may give every command that every lane allows. -/

/-- What the controller of a car may command, with any guard. -/
theorem mem_ctrlCar_iff {A b B : ℝ}
    {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop}
    {cars : Finset Car} {i : Car} {x v : Car → ℝ} {ai : ℝ} :
    ai ∈ SetM.run (ctrlCar A b B guard cars i x v) ↔
      (-B ≤ ai ∧ ai ≤ -b) ∨
      (∃ l, l.IsLeaderOf i cars x ∧ guard x v i l ∧ -B ≤ ai ∧ ai ≤ A) ∨
      (v i = 0 ∧ ai = 0) := by
  simp only [ctrlCar, mem_run_orElse, mem_run_bind, mem_run_choose, mem_run_chooseFrom,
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

/-- The controller of the highway may give every active car an acceleration that every lane it
occupies allows, and every other car `0`. -/
theorem mem_ghcController_of {A b B : ℝ} {lanes : Finset Lane}
    {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop} {cars : Lane → Finset Car}
    {x v : Car → ℝ} {a : Accel}
    (hAct : ∀ i ∈ lanes.biUnion cars, ∀ l ∈ lanes, i ∈ cars l →
      a i ∈ SetM.run (ctrlCar A b B guard (cars l) i x v))
    (hFrame : ∀ i, i ∉ lanes.biUnion cars → a i = 0) :
    a ∈ SetM.run (ghcController A b B lanes guard cars x v) := by
  unfold ghcController
  simp only [bind_pure]
  refine mem_forIn_update_of _ (Finset.nodup_toList _) _ _ (fun i hi r => ?_)
    fun i hi => hFrame i (mt Finset.mem_toList.mpr hi)
  -- The car chooses `a i`; then every lane it occupies checks it.
  refine mem_run_bind_of (x := a i) mem_choose
    (mem_run_bind_of (mem_forIn_list_self _ _ fun l hl => ?_)
      (Set.mem_singleton _))
  split_ifs with hil
  · exact mem_run_bind_of (mem_ensure_of (u := ())
      (hAct i (Finset.mem_toList.mp hi) l (Finset.mem_toList.mp hl) hil)) (Set.mem_singleton _)
  · exact Set.mem_singleton _

/-! ## The event-triggered model -/

/-- The event region for GHC: every lane keeps pairwise weak stopping-distance order. -/
def ghcEventRegion (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car) : OdeSt → Prop :=
  fun (x, v) =>
    ∀ l ∈ lanes, ∀ i ∈ cars l, ∀ j ∈ cars l,
      x j ≤ x i ∨ x i + v i ^ 2 / (2 * b) ≤ x j + v j ^ 2 / (2 * B)

/-- Event-triggered global highway control. -/
def ghcEvent (A b B : ℝ) (hbB : b ≤ B) (lanes : Finset Lane) :
    SimpleEventTriggeredModel (carsPlant fun cars : Lane → Finset Car => lanes.biUnion cars)
      Unit where
  -- beyond defaults to the closure of the complement; closedness and coverage are automatic
  events _ := ghcEventRegion b B lanes
  environment cars := fun (x, v) => ghcUpdate b B lanes cars x v
  controller cars _ := fun (x, v) _ =>
    ghcController A b B lanes (fun x v i k => i.IsBehind k b B x v) cars x v

#show_hp ghcEvent

/-- Time-triggered GHC refines event-triggered GHC from any safe highway state. -/
theorem ghc_refines_ghcEvent (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (lanes : Finset Lane) (x : Config (Lane → Finset Car) Accel OdeSt)
    (hSafe : SafeHighway b B lanes x.context x.state) :
    SetM.run ((ghc A b B ε hbB lanes).program x) ⊆
      SetM.run ((ghcEvent A b B hbB lanes).program x) := by
  refine (ghc A b B ε hbB lanes).refines_event (ghcEvent A b B hbB lanes)
    (ghc_safety A b B ε hA hb hbB lanes) ?_ (fun _ _ _ _ => subset_rfl) ?_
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
    obtain ⟨hAct, hFrame⟩ :=
      (ghcController_spec A b B lanes (Safe_ε A b B ε) cars x v).le_wp trivial a ha
    refine mem_ghcController_of (fun i hi l hl hil => ?_) hFrame
    rcases mem_ctrlCar_iff.mp (hAct i hi l hl hil) with hB | ⟨k, hLead, _, hAcc⟩ | hStop
    · exact mem_ctrlCar_iff.mpr (Or.inl hB)
    · exact mem_ctrlCar_iff.mpr
        (Or.inr (Or.inl ⟨k, hLead, (hInv l hl).2.2 i hil k hLead.2.1 hLead, hAcc⟩))
    · exact mem_ctrlCar_iff.mpr (Or.inr (Or.inr hStop))

end FM11.Structured
