import CPSLib.Examples.ACASX.Structured.Proof

/-!
# ACASX Model 5: a safeable run that stops in time

Model 5 (`Structured.safeable`) displays a new advisory only if it is safeable: safe for its
horizon, with a safe follow-up at the end of it. The follow-up is safe if followed forever, but
it need not be safeable itself. So a run can reach the end of a horizon with no advisory left to
display, and then it cannot get past that time. This file proves such a run, so Theorem 5 holds
as a safety claim (`Structured.safeable_safe`) but not as a `Verified` one
(`safeable_not_verified`).

The constants are `rp = 0`, `hp = 1`, `rv = 0`, `alo = aup = 1`, a horizon of `1`,
`vloEx = 1` and `vupEx = -1`. They meet `Bounds`.
1. `start_safeable`: the intruder is `5/2` above the ownship, which flies level. The advisory
   `{up, 0, 1}` at clock `0` is safeable through its upper branch: the reversal `{down, -1}` is
   safe from the end of the horizon.
2. `climb_run`: the pilot keeps the advisory and climbs at `a = 1` for the whole horizon. The
   intruder is then `2` above, and the ownship climbs at `1`.
3. `stuck_not_safeable`: there no advisory is safeable for a new horizon. The reversal
   `{down, -1}` is safe, but its strengthening `{down, vloEx}` climbs at `1`. `vloEx` and
   `vupEx` are fixed targets that do not depend on the advisory's direction.
4. `stuck_not_continues`: keeping the advisory allows only flows of length `0`, so no run from
   there gets past time `1`.

With a horizon of `0` every flow has length `0`, so no run of Model 5 makes progress at all.
-/

noncomputable section

open CPSLib

namespace ACASX.Structured.SafeableTimeLock

/-- A horizon of one second. -/
def horizon : Duration := ⟨1, zero_le_one⟩

/-- Model 5 with `rp = 0`, `hp = 1`, `rv = 0`, `alo = aup = 1`, `vloEx = 1` and `vupEx = -1`. -/
abbrev model := safeable 0 1 0 1 1 le_rfl horizon 1 (-1)

/-- Climb at a rate between `0` and `1`. -/
def climb : ConsistentAdvisory := ⟨⟨.up, 0, 1⟩, by norm_num [Direction.sign]⟩

/-- The intruder `5/2` above the ownship, which flies level. -/
def start : Encounter := ⟨0, 5 / 2, 0⟩

/-- The intruder `2` above the ownship, which climbs at `1`. -/
def stuck : Encounter := ⟨0, 2, 1⟩

/-- `climb` displayed in `start`, at clock `0`. -/
def initial : Config Unit ClockedCommand (Encounter × ℝ) := ⟨(), ⟨⟨climb, 1⟩, 0⟩, (start, 0), 0⟩

/-- `climb` at the end of its horizon, in `stuck`. -/
def atHorizon : Config Unit ClockedCommand (Encounter × ℝ) :=
  ⟨(), ⟨⟨climb, 1⟩, 0⟩, (stuck, 1), 1⟩

/-! ## The run -/

/-- `climb` is safeable in `start`: the reversal `{down, -1}` is safe from the end of the
horizon. -/
theorem start_safeable : SafeableRegion 0 1 0 1 1 horizon 1 (-1) climb (start, 0) := by
  refine ⟨zero_le_one, Or.inr ⟨fun tn hn ⟨hIncl, hA⟩ => ?_, fun hn vn ⟨hA, hV⟩ => ?_⟩⟩
  · change tn ≤ 1 - 0 at hIncl
    right
    change (1 : ℝ) < 1 * (5 / 2 - hn)
    simp only [Advisory.DisplacementUp, Advisory.shortfallOf, climb,
      TwoSidedAdvisory.upperAdvisory, Direction.sign, start, displacement] at hA
    norm_num at hA
    rcases hA with ⟨_, hlt, rfl⟩ | ⟨_, rfl⟩ <;> nlinarith
  · simp only [Advisory.DisplacementUp, Advisory.shortfallOf, climb,
      TwoSidedAdvisory.upperAdvisory, Direction.sign, start, horizon] at hA hV
    norm_num at hA hV
    subst hA hV
    dsimp only
    intro t hn' hA'
    right
    change (-1 : ℝ) * ((5 / 2 - 1 / 2) - hn') < -1
    simp only [Advisory.DisplacementLo, Advisory.shortfallOf, climb, reduceCtorEq, ↓reduceIte,
      Direction.sign, displacement] at hA'
    norm_num at hA'
    rcases hA' with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> nlinarith [sq_nonneg (t - 1)]

/-- The pilot keeps `climb` and climbs at `a = 1` to the end of its horizon. -/
theorem climb_run : atHorizon ∈ SetM.run (model.program initial) := by
  have hc : (⟨⟨climb, 1⟩, 0⟩ : ClockedCommand) ∈
      SetM.run (model.controller () initial.command initial.state initial.time) :=
    (mem_clockedController (Safe := fun encounter advisory =>
      advisory.SafeableFor encounter 0 1 0 1 1 horizon 0 1 (-1))).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (by norm_num [climb, TwoSidedAdvisory.lowerAdvisory,
        Direction.sign]), Or.inl (by norm_num [climb, TwoSidedAdvisory.upperAdvisory,
        Direction.sign, start])⟩
  have hStep := model.mem_step_of_evolution initial (Set.mem_singleton _) hc zero_le_one ()
    (clockedFlight_isEvolution 0 1 _ start 0 1 fun _ _ => trivial)
    (fun t ht => ⟨by change 0 + t ≤ 1 - 0; linarith [ht.2],
      Or.inr (by norm_num [climb, TwoSidedAdvisory.lowerAdvisory, Direction.sign]),
      Or.inl (by
        change (1 : ℝ) * (0 + 1 * t) ≤ 1 * 1 ∧ (1 : ℝ) * 1 ≤ 1
        constructor <;> linarith [ht.2])⟩)
  have hEnd : (⟨(), ⟨⟨climb, 1⟩, 0⟩, (flightAt 0 1 start 1, 0 + 1), initial.time + 1⟩ :
      Config Unit ClockedCommand (Encounter × ℝ)) = atHorizon := by
    simp only [flightAt, start, atHorizon, stuck, initial]
    norm_num
  rw [← hEnd]
  exact model.mem_program_step (model.mem_program_self initial) hStep

/-! ## No advisory is safeable at the end of the horizon -/

/-- At time `0` the ownship has not moved under any advisory. -/
theorem displacementLo_zero {alo v : ℝ} (halo : 0 < alo) (advisory : Advisory) :
    advisory.DisplacementLo alo v 0 0 := by
  by_cases h : 0 < advisory.shortfallOf v / alo
  · exact Or.inl ⟨le_rfl, h, by simp [displacement]⟩
  · have hZero : advisory.shortfallOf v = 0 := le_antisymm
      (by linarith [(div_le_iff₀ halo).mp (not_lt.mp h)]) (le_max_left _ _)
    exact Or.inr ⟨not_lt.mp h, by rw [hZero]; ring⟩

theorem displacementUp_zero {aup v : ℝ} (haup : 0 < aup) (advisory : Advisory) :
    advisory.DisplacementUp aup v 0 0 := by
  by_cases h : 0 < advisory.shortfallOf v / aup
  · exact Or.inl ⟨le_rfl, h, by simp [displacement]⟩
  · have hZero : advisory.shortfallOf v = 0 := le_antisymm
      (by linarith [(div_le_iff₀ haup).mp (not_lt.mp h)]) (le_max_left _ _)
    exact Or.inr ⟨not_lt.mp h, by rw [hZero]; ring⟩

/-- In `stuck` no advisory is safeable for a new horizon: the intruder is too close above for
the lower branch of an upward advisory and for the upper branch of a downward one, an upward
advisory's upper bound climbs into it, and the strengthening `{down, vloEx}` of a downward
advisory climbs. -/
theorem stuck_not_safeable (advisory : TwoSidedAdvisory) :
    ¬ advisory.SafeableFor stuck 0 1 0 1 1 horizon 0 1 (-1) := by
  obtain ⟨direction, lower, upper⟩ := advisory
  have hIncl0 : (TimeHorizon.bounded horizon).includes 0 0 := by
    change (0 : ℝ) ≤ 1 - 0
    norm_num
  have hIncl1 : (TimeHorizon.bounded horizon).includes 0 1 := by
    change (1 : ℝ) ≤ 1 - 0
    norm_num
  cases direction with
  | up =>
    rintro (⟨hLo, -⟩ | ⟨hUp, -⟩)
    · -- the intruder is above: the lower branch fails at once
      have h := hLo 0 0 ⟨hIncl0, displacementLo_zero one_pos _⟩
      change (0 : ℝ) < |0 - 0 * 0| ∨ (1 : ℝ) * (2 - 0) < -1 at h
      norm_num at h
    · -- the upper bound climbs `1` within the horizon, into the intruder
      have hFar : ∀ hn, 1 ≤ hn → (⟨.up, upper⟩ : Advisory).DisplacementUp 1 1 1 hn → False := by
        intro hn h1 hA
        have h := hUp 1 hn ⟨hIncl1, hA⟩
        change (0 : ℝ) < |0 - 0 * 1| ∨ (1 : ℝ) < 1 * (2 - hn) at h
        norm_num at h
        linarith
      set s := max 0 (upper - 1) with hs
      have hShort : (⟨.up, upper⟩ : Advisory).shortfallOf 1 = s := by
        simp [Advisory.shortfallOf, Direction.sign, hs]
      by_cases hLong : 1 < s
      · refine hFar (1 / 2 + 1) (by norm_num) (Or.inl ⟨zero_le_one, ?_, ?_⟩)
        · rw [hShort, div_one]
          exact hLong
        · simp [displacement, Direction.sign]
      · have hMax : max (1 * upper) (1 * 1) = 1 + s := by
          rw [one_mul, one_mul, hs]
          rcases le_total upper 1 with h | h
          · rw [max_eq_right h, max_eq_left (by linarith)]
            ring
          · rw [max_eq_left h, max_eq_right (by linarith)]
            ring
        have hs0 : 0 ≤ s := le_max_left _ _
        refine hFar (1 + s - s ^ 2 / 2) (by nlinarith) (Or.inr ⟨?_, ?_⟩)
        · rw [hShort, div_one]
          exact not_lt.mp hLong
        · change 1 + s - s ^ 2 / 2 = 1 * max (1 * upper) (1 * 1) * 1 -
            1 * (⟨.up, upper⟩ : Advisory).shortfallOf 1 ^ 2 / (2 * 1)
          rw [hMax, hShort]
          ring
  | down =>
    rintro (⟨hLo, hFollow⟩ | ⟨hUp, -⟩)
    · by_cases hLower : 1 ≤ lower
      · -- following the lower target, the ownship climbs at least `1` into the intruder
        have hShort : (⟨.down, lower⟩ : Advisory).shortfallOf 1 = 0 := by
          simp only [Advisory.shortfallOf, Direction.sign]
          exact max_eq_left (by linarith)
        have h := hLo 1 lower ⟨hIncl1, Or.inr ⟨by
          change (⟨.down, lower⟩ : Advisory).shortfallOf 1 / 1 ≤ 1
          rw [hShort]
          norm_num, by
          change lower = lower * 1 - -1 * (⟨.down, lower⟩ : Advisory).shortfallOf 1 ^ 2 / (2 * 1)
          rw [hShort]
          ring⟩⟩
        change (0 : ℝ) < |0 - 0 * 1| ∨ (-1 : ℝ) * (2 - lower) < -1 at h
        norm_num at h
        linarith
      · -- the strengthening `{down, vloEx}` climbs at `1`, into the intruder
        have hShort : (⟨.down, lower⟩ : Advisory).shortfallOf 1 = 1 - lower := by
          simp only [Advisory.shortfallOf, Direction.sign]
          rw [max_eq_right (by linarith)]
          ring
        have hClimb : ∀ hn vn, 0 ≤ hn → vn ≤ 1 →
            (⟨.down, lower⟩ : Advisory).EndpointLo 1 1 1 hn vn → False := by
          intro hn vn hn0 hvn hEnd
          have hSafe := hFollow hn vn (by
            simpa [horizon, TwoSidedAdvisory.lowerAdvisory, stuck] using hEnd)
          have hShortNext : (⟨.down, 1⟩ : Advisory).shortfallOf vn = 0 := by
            simp only [Advisory.shortfallOf, Direction.sign]
            exact max_eq_left (by linarith)
          have h := hSafe 1 1 (Or.inr ⟨by
            change (⟨.down, 1⟩ : Advisory).shortfallOf vn / 1 ≤ 1
            rw [hShortNext]
            norm_num, by
            change (1 : ℝ) = 1 * 1 - -1 * (⟨.down, 1⟩ : Advisory).shortfallOf vn ^ 2 / (2 * 1)
            rw [hShortNext]
            ring⟩)
          change (0 : ℝ) < |0 - 0 * (1 - 0) - 0 * 1| ∨ (-1 : ℝ) * ((2 - hn) - 1) < -1 at h
          norm_num at h
          linarith
        by_cases hLong : 1 < 1 - lower
        · refine hClimb (1 / 2) 0 (by norm_num) zero_le_one
            ⟨Or.inl ⟨zero_le_one, ?_, ?_⟩, Or.inl ⟨zero_le_one, ?_, ?_⟩⟩ <;>
            simp only [hShort, div_one, displacement, Direction.sign] <;> norm_num [hLong]
        · have hTime : (⟨.down, lower⟩ : Advisory).shortfallOf 1 / 1 ≤ 1 := by
            rw [hShort, div_one]
            exact not_lt.mp hLong
          refine hClimb (lower + (1 - lower) ^ 2 / 2) lower (by nlinarith) (by linarith)
            ⟨Or.inr ⟨hTime, ?_⟩, Or.inr ⟨hTime, rfl⟩⟩
          change lower + (1 - lower) ^ 2 / 2 =
            lower * 1 - -1 * (⟨.down, lower⟩ : Advisory).shortfallOf 1 ^ 2 / (2 * 1)
          rw [hShort]
          ring
    · -- the intruder is above: the upper branch of a downward advisory fails at once
      have h := hUp 0 0 ⟨hIncl0, displacementUp_zero one_pos _⟩
      change (0 : ℝ) < |0 - 0 * 0| ∨ (1 : ℝ) < -1 * (2 - 0) at h
      norm_num at h

/-! ## The run cannot go on -/

/-- At the end of the horizon a flow has length `0`. -/
theorem flow_at_horizon {encounter : Encounter} {c : ClockedCommand} {s : Encounter × ℝ}
    {d : ℝ} (h : (s, d) ∈ SetM.run (model.flow () c (encounter, 1) 0)) :
    s = (encounter, 1) ∧ d = 0 := by
  rw [TriggeredModel.flow_def] at h
  simp only [mem_run_bind, mem_run_choose, true_and] at h
  obtain ⟨_, h⟩ := h
  obtain ⟨path, hd, h0, hODE, hDom, hEnd⟩ := mem_evolve_clocked _ _ h
  have hSol := clockedFlight_solution 0 c.a (fun _ => True) encounter 1 path d
    ⟨h0, fun _ _ => trivial, hODE⟩
  have hFinish := (hDom d ⟨hd, le_rfl⟩).1
  rw [hSol d ⟨hd, le_rfl⟩] at hFinish
  have hClock : 1 + d ≤ 1 - 0 := hFinish.1
  have hd0 : d = 0 := le_antisymm (by linarith) hd
  subst hd0
  rw [← hEnd, h0]
  exact ⟨rfl, rfl⟩

/-- At the end of the horizon, every cycle keeps the advisory and takes no time. -/
theorem step_at_horizon (x : Config Unit ClockedCommand (Encounter × ℝ))
    (hx : x.state = (stuck, 1) ∧ x.time = 1) :
    ∀ y ∈ SetM.run (model.step x), y.state = (stuck, 1) ∧ y.time = 1 := by
  obtain ⟨k, c, s, t⟩ := x
  obtain ⟨hs, ht⟩ := hx
  change s = (stuck, 1) at hs
  change t = 1 at ht
  subst hs ht
  intro y hy
  obtain ⟨k, -, c', hc, s', d, hf, rfl⟩ := (model.mem_step_iff_of_no_interrupt rfl _ y).mp hy
  have hClock : c'.clock = 1 := by
    rcases ((mem_clockedController (Safe := fun encounter advisory =>
      advisory.SafeableFor encounter 0 1 0 1 1 horizon 0 1 (-1))).mp hc).1 with
      ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact (stuck_not_safeable _ h).elim
  have hf' : (s', d) ∈ SetM.run (model.flow k c' (stuck, 1) 0) := by
    rw [← hClock]
    exact hf
  obtain ⟨rfl, rfl⟩ := flow_at_horizon hf'
  exact ⟨rfl, add_zero 1⟩

/-- From the end of the horizon, keeping the advisory with `a = 0`, no run gets past time `1`. -/
theorem stuck_not_continues : ¬ model.Continues atHorizon := by
  intro h
  have hc : (⟨⟨climb, 0⟩, 1⟩ : ClockedCommand) ∈
      SetM.run (model.controller () atHorizon.command atHorizon.state atHorizon.time) :=
    (mem_clockedController (Safe := fun encounter advisory =>
      advisory.SafeableFor encounter 0 1 0 1 1 horizon 0 1 (-1))).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inl (by norm_num [climb, TwoSidedAdvisory.lowerAdvisory,
        Direction.sign, stuck]), Or.inr (by norm_num [climb, TwoSidedAdvisory.upperAdvisory,
        Direction.sign])⟩
  obtain ⟨y, hy, hT⟩ := (h () (Set.mem_singleton _) _ hc).1 1
  simp only [mem_run_bind] at hy
  obtain ⟨⟨s, d⟩, hf, hy⟩ := hy
  obtain ⟨rfl, rfl⟩ := flow_at_horizon (encounter := stuck) hf
  have hTime := (model.program_invariant (fun y => y.state = (stuck, 1) ∧ y.time = 1)
    step_at_horizon _ ⟨rfl, add_zero 1⟩ y hy).2
  change (1 : ℝ) + 1 ≤ y.time at hT
  linarith

/-- Theorem 5 is not `Verified`: for these constants, which meet `Bounds`, a run from the safeable
region stops in time. -/
theorem safeable_not_verified : ¬ ∀ (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (duration : Duration) (vloEx vupEx : ℝ), Bounds rp hp rv alo →
    (safeable rp hp rv alo aup haup duration vloEx vupEx).Verified
      (pre := fun x =>
        SafeableRegion rp hp rv alo aup duration vloEx vupEx x.command.advisory x.state)
      (post := fun x =>
        SafeableSafe rp hp rv alo aup duration vloEx vupEx x.command.advisory x.state) := by
  intro h
  have hBounds : Bounds 0 1 0 1 := ⟨le_rfl, one_pos, le_rfl, one_pos⟩
  exact stuck_not_continues ((h 0 1 0 1 1 le_rfl horizon 1 (-1) hBounds).continues initial
    start_safeable atHorizon climb_run)

end ACASX.Structured.SafeableTimeLock
