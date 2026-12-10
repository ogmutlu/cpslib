import CPSLib.Examples.ACASX.Structured.Proof

/-!
# ACASX Model 5: a safeable run that stops in time

Model 5 displays a new advisory only if it is safeable: safe for its horizon, with a safe
follow-up at the end of it. The follow-up is safe if followed forever, but it need not be
safeable itself. So a run can reach the end of a horizon with no advisory left to display, and
then it cannot get past that time. This file proves such a run for Model 5 as the KYX artifact
states it (`model`), with escape targets fixed as vertical speeds, for all targets
`vloEx ≠ vupEx`. Theorem 5 holds for it as a safety claim, but not as a `Verified` one
(`safeable_not_verified`). `Structured.safeableModel` therefore uses escape speeds relative to
the advisory's direction, and is `Verified` (`Structured.safeable_verified`).

The targets are shared by both directions: an advisory's strengthening has target `vloEx` and its
reversal has target `vupEx`, whatever its direction. If `vupEx < vloEx`, the strengthening
`{down, vloEx}` of a downward advisory is weaker than the reversal `{down, vupEx}` of an upward
one. The run below climbs towards an intruder above, safeable through that reversal. At the end
of the horizon the reversal is still safe, but displaying it needs its strengthening to be safe
as well, and it is not. If `vloEx < vupEx`, the mirrored run descends towards an intruder below.

The other constants are `rp = 0`, `hp = 2`, `rv = 1`, `alo = aup = 1` and a horizon of `1`. They
meet `Bounds`. With `rp = 0` the aircraft are horizontally separated except when they cross,
which happens `2` after the end of the horizon. `ε = min |vloEx - vupEx| 1` is the margin by which
the reversal passes the intruder.
1. `climbStart_safeable`: the ownship climbs at `vupEx`, the intruder `3vupEx + 3 + ε` above.
   The advisory `{up, vupEx + 1, vupEx + 1}` at clock `0` is safeable through its upper branch.
2. The pilot accelerates by `1` for the whole horizon. The intruder is then
   `2vupEx + 5/2 + ε` above, and the ownship climbs at `vupEx + 1` (`climbStuck`).
3. `climbStuck_not_safeable`: there no advisory is safeable for a new horizon.
4. `stuck_not_timeLockFree`: keeping the advisory allows only flows of length `0`, so no run from
   there gets past time `1`.
`descendStart_safeable` and `descendStuck_not_safeable` are the mirror image.

With `vloEx = vupEx` this argument fails: at the end of the horizon the reversal can be displayed,
and its strengthening is the reversal itself. With a horizon of `0` every flow has length `0`, so
no run of Model 5 makes progress at all, whatever the targets.
-/

noncomputable section

open CPSLib

namespace ACASX.Structured.SafeableTimeLock

/-- A horizon of one second. -/
def horizon : Duration := ⟨1, zero_le_one⟩

/-- Model 5 as the KYX artifact states it: a new advisory must be safeable with the escape targets
`vloEx` and `vupEx`, shared by both directions. With `rp = 0`, `hp = 2`, `rv = 1`,
`alo = aup = 1` and a horizon of `1`. -/
abbrev model (vloEx vupEx : ℝ) :=
  clockedModel
    (rv := 1)
    (alo := 1)
    (aup := 1)
    (haup := le_rfl)
    (limit := .bounded horizon)
    (Safe := fun encounter advisory =>
      advisory.SafeableFor encounter 0 2 1 1 1 horizon 0 vloEx vupEx)

/-- The region of `model`: the clock is within the horizon, and `advisory` is safeable for the
rest of it with the targets `vloEx` and `vupEx`. -/
def Region (vloEx vupEx : ℝ) (advisory : ConsistentAdvisory) : ClockedEncounter → Prop
  | ⟨encounter, clock⟩ =>
    clock ≤ horizon.val ∧ advisory.SafeableFor encounter 0 2 1 1 1 horizon clock vloEx vupEx

/-- The postcondition of `model`: no NMAC, and the encounter is in its region. -/
def Safe (vloEx vupEx : ℝ) (advisory : ConsistentAdvisory) : ClockedEncounter → Prop
  | ⟨encounter, clock⟩ =>
    NoNMAC 0 2 encounter ∧ clock ≤ horizon.val ∧
      advisory.SafeableFor encounter 0 2 1 1 1 horizon clock vloEx vupEx

/-- These constants meet Model 5's assumptions. -/
theorem bounds : Bounds 0 2 1 1 := ⟨le_rfl, two_pos, zero_le_one, one_pos⟩

/-- The margin by which the reversal passes the intruder. -/
def margin (vloEx vupEx : ℝ) : ℝ := min |vloEx - vupEx| 1

theorem margin_pos {vloEx vupEx : ℝ} (hne : vloEx ≠ vupEx) : 0 < margin vloEx vupEx :=
  lt_min (abs_pos.mpr (sub_ne_zero.mpr hne)) one_pos

theorem margin_nonneg (vloEx vupEx : ℝ) : 0 ≤ margin vloEx vupEx :=
  le_min (abs_nonneg _) zero_le_one

theorem margin_le_one (vloEx vupEx : ℝ) : margin vloEx vupEx ≤ 1 := min_le_right _ _

theorem margin_le_abs (vloEx vupEx : ℝ) : margin vloEx vupEx ≤ |vloEx - vupEx| :=
  min_le_left _ _

/-! ## The reference trajectories, with `alo = aup = 1` -/

theorem exists_endpointLo (advisory : Advisory) (v : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ hn vn, advisory.EndpointLo 1 v τ hn vn := by
  by_cases h : τ < advisory.shortfallOf v / 1
  · exact ⟨_, _, Or.inl ⟨hτ, h, rfl⟩, Or.inl ⟨hτ, h, rfl⟩⟩
  · exact ⟨_, _, Or.inr ⟨not_lt.mp h, rfl⟩, Or.inr ⟨not_lt.mp h, rfl⟩⟩

theorem exists_endpointUp (advisory : Advisory) (v : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ hn vn, advisory.EndpointUp 1 v τ hn vn := by
  by_cases h : τ < advisory.shortfallOf v / 1
  · exact ⟨_, _, Or.inl ⟨hτ, h, rfl⟩, Or.inl ⟨hτ, h, rfl⟩⟩
  · exact ⟨_, _, Or.inr ⟨not_lt.mp h, rfl⟩, Or.inr ⟨not_lt.mp h, rfl⟩⟩

/-- The lower trajectory moves in the advisory's direction at most as if it accelerated all
along, and at most at the target velocity. -/
theorem displacementLo_le {direction : Direction} {target v t hn : ℝ} (ht : 0 ≤ t)
    (h : (⟨direction, target⟩ : Advisory).DisplacementLo 1 v t hn) :
    direction.sign * hn ≤ direction.sign * v * t + t ^ 2 / 2 ∧
      direction.sign * hn ≤ direction.sign * target * t := by
  cases direction <;>
    simp only [Advisory.DisplacementLo, Advisory.shortfallOf, Direction.sign, displacement,
      div_one, mul_one] at h ⊢
  · rcases h with ⟨-, hlt, rfl⟩ | ⟨hle, rfl⟩
    · have hs : t < 1 * (target - v) := (lt_max_iff.mp hlt).resolve_left (not_lt.mpr ht)
      constructor <;> nlinarith
    · have h1 := le_max_left 0 (1 * (target - v))
      have h2 := le_max_right 0 (1 * (target - v))
      rcases max_cases 0 (1 * (target - v)) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm] at hle ⊢ <;>
        constructor <;> nlinarith
  · rcases h with ⟨-, hlt, rfl⟩ | ⟨hle, rfl⟩
    · have hs : t < -1 * (target - v) := (lt_max_iff.mp hlt).resolve_left (not_lt.mpr ht)
      constructor <;> nlinarith
    · have h1 := le_max_left 0 (-1 * (target - v))
      have h2 := le_max_right 0 (-1 * (target - v))
      rcases max_cases 0 (-1 * (target - v)) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm] at hle ⊢ <;>
        constructor <;> nlinarith

/-- At the end of the lower trajectory, the velocity in the advisory's direction has grown by
at most `τ`. -/
theorem endpointLo_velocity_le {direction : Direction} {target v τ hn vn : ℝ}
    (h : (⟨direction, target⟩ : Advisory).EndpointLo 1 v τ hn vn) :
    direction.sign * vn ≤ direction.sign * v + τ := by
  obtain ⟨-, h⟩ := h
  cases direction <;>
    simp only [Advisory.shortfallOf, Direction.sign, div_one] at h ⊢
  · rcases h with ⟨-, -, rfl⟩ | ⟨hle, hvn⟩
    · linarith
    · rw [hvn]
      linarith [le_max_right 0 (1 * (target - v))]
  · rcases h with ⟨-, -, rfl⟩ | ⟨hle, hvn⟩
    · linarith
    · rw [hvn]
      linarith [le_max_right 0 (-1 * (target - v))]

/-- The upper trajectory moves in the advisory's direction at least at the initial velocity. -/
theorem le_displacementUp {direction : Direction} {target v t hn : ℝ} (ht : 0 ≤ t)
    (h : (⟨direction, target⟩ : Advisory).DisplacementUp 1 v t hn) :
    direction.sign * v * t ≤ direction.sign * hn := by
  cases direction <;>
    simp only [Advisory.DisplacementUp, Advisory.shortfallOf, Direction.sign, displacement,
      div_one, mul_one] at h ⊢
  · rcases h with ⟨-, -, rfl⟩ | ⟨hle, rfl⟩
    · nlinarith
    · rcases le_total target v with hv | hv
      · rw [max_eq_left (by linarith : 1 * (target - v) ≤ 0), max_eq_right (by linarith)]
        nlinarith
      · rw [max_eq_right (by linarith : 0 ≤ 1 * (target - v)), max_eq_left (by linarith)]
        rw [max_eq_right (by linarith : 0 ≤ 1 * (target - v))] at hle
        nlinarith
  · rcases h with ⟨-, -, rfl⟩ | ⟨hle, rfl⟩
    · nlinarith
    · rcases le_total v target with hv | hv
      · rw [max_eq_left (by linarith : -1 * (target - v) ≤ 0), max_eq_right (by linarith)]
        nlinarith
      · rw [max_eq_right (by linarith : 0 ≤ -1 * (target - v)), max_eq_left (by linarith)]
        rw [max_eq_right (by linarith : 0 ≤ -1 * (target - v))] at hle
        nlinarith

/-- At the end of the upper trajectory, the velocity in the advisory's direction has not
decreased. -/
theorem endpointUp_velocity_ge {direction : Direction} {target v τ hn vn : ℝ} (hτ : 0 ≤ τ)
    (h : (⟨direction, target⟩ : Advisory).EndpointUp 1 v τ hn vn) :
    direction.sign * v ≤ direction.sign * vn := by
  obtain ⟨-, h⟩ := h
  cases direction <;>
    simp only [Advisory.shortfallOf, Direction.sign, div_one] at h ⊢
  · rcases h with ⟨-, -, rfl⟩ | ⟨-, rfl⟩
    · linarith
    · linarith [le_max_right (1 * target) (1 * v)]
  · rcases h with ⟨-, -, rfl⟩ | ⟨-, rfl⟩
    · linarith
    · linarith [le_max_right (-1 * target) (-1 * v)]

/-! ## The climbing run, for `vupEx < vloEx` -/

/-- Climb towards the reversal target `vupEx` plus one. -/
def climb (vupEx : ℝ) : ConsistentAdvisory := ⟨⟨.up, vupEx + 1, vupEx + 1⟩, le_rfl⟩

/-- The ownship climbs at `vupEx`, the intruder `3` ahead and `3vupEx + 3 + ε` above. -/
def climbStart (vloEx vupEx : ℝ) : Encounter :=
  ⟨3, 3 * vupEx + 3 + margin vloEx vupEx, vupEx⟩

/-- The ownship climbs at `vupEx + 1`, the intruder `2` ahead and `2vupEx + 5/2 + ε` above. -/
def climbStuck (vloEx vupEx : ℝ) : Encounter :=
  ⟨2, 2 * vupEx + 5 / 2 + margin vloEx vupEx, vupEx + 1⟩

/-- `climb` is safeable at `climbStart`: the reversal `{down, vupEx}` passes the intruder by
`2 + ε` below. -/
theorem climbStart_safeable {vloEx vupEx : ℝ} (hne : vloEx ≠ vupEx) :
    (climb vupEx).SafeableFor (climbStart vloEx vupEx) 0 2 1 1 1 horizon 0 vloEx vupEx := by
  have hε := margin_pos hne
  refine Or.inr ⟨fun tn hn hIncl => Or.inl ?_, fun hn vn hEnd t hn' hD => ?_⟩
  · replace hIncl : tn ≤ 1 - 0 := hIncl.1
    change (0 : ℝ) < |3 - 1 * tn|
    exact abs_pos.mpr (by linarith)
  · simp only [Advisory.EndpointUp, Advisory.DisplacementUp, Advisory.shortfallOf, climb,
      TwoSidedAdvisory.upperAdvisory, Direction.sign, climbStart, horizon] at hEnd
    norm_num at hEnd
    obtain ⟨rfl, rfl⟩ := hEnd
    simp only [Advisory.DisplacementLo, Advisory.shortfallOf, climb, reduceCtorEq, ↓reduceIte,
      Direction.sign, displacement] at hD
    norm_num at hD
    change (0 : ℝ) < |3 - 1 * (1 - 0) - 1 * t| ∨
      -1 * ((3 * vupEx + 3 + margin vloEx vupEx - (vupEx + 1 - 1 / 2)) - hn') < -2
    by_cases ht : t = 2
    · subst ht
      right
      rcases hD with ⟨-, h, -⟩ | ⟨-, rfl⟩
      · norm_num at h
      · linarith
    · left
      exact abs_pos.mpr fun h => ht (by linarith)

/-- At `climbStuck` no advisory is safeable for a new horizon. The intruder cannot be passed
above. Below, an upward advisory delays the reversal by a second, and a downward advisory's
strengthening `{down, vloEx}` is weaker than the reversal. -/
theorem climbStuck_not_safeable {vloEx vupEx : ℝ} (hlt : vupEx < vloEx)
    (advisory : TwoSidedAdvisory) :
    ¬ advisory.SafeableFor (climbStuck vloEx vupEx) 0 2 1 1 1 horizon 0 vloEx vupEx := by
  have hε0 := margin_nonneg vloEx vupEx
  have hε1 := margin_le_one vloEx vupEx
  have hεL : margin vloEx vupEx ≤ vloEx - vupEx := by
    have := margin_le_abs vloEx vupEx
    rwa [abs_of_pos (sub_pos.mpr hlt)] at this
  have hτ : (0 : ℝ) ≤ horizon.val - 0 := by norm_num [horizon]
  have hτ1 : horizon.val - 0 = 1 := by norm_num [horizon]
  obtain ⟨direction, lower, upper⟩ := advisory
  cases direction with
  | up =>
    rintro (⟨-, hFollow⟩ | ⟨-, hFollow⟩)
    · -- passing above: at most `2vupEx + 4` higher, `1/2 + ε` short
      obtain ⟨hn, vn, hEnd⟩ := exists_endpointLo ⟨.up, lower⟩ (vupEx + 1) hτ
      obtain ⟨hn', vn', hEnd'⟩ := exists_endpointLo ⟨.up, vloEx⟩ vn zero_le_one
      have h := hFollow hn vn hEnd 1 hn' hEnd'.1
      have h1 := (displacementLo_le hτ hEnd.1).1
      have h2 := endpointLo_velocity_le hEnd
      have h3 := (displacementLo_le zero_le_one hEnd'.1).1
      rw [hτ1] at h1 h2 h
      simp only [Direction.sign, climbStuck, AircraftSeparatedLo] at h h1 h2 h3
      norm_num at h
      linarith
    · -- passing below: the reversal starts a second late
      obtain ⟨hn, vn, hEnd⟩ := exists_endpointUp ⟨.up, upper⟩ (vupEx + 1) hτ
      obtain ⟨hn', vn', hEnd'⟩ := exists_endpointLo ⟨.down, vupEx⟩ vn zero_le_one
      have h := hFollow hn vn hEnd 1 hn' hEnd'.1
      have h1 := le_displacementUp hτ hEnd.1
      have h2 := endpointUp_velocity_ge hτ hEnd
      have h3 := (displacementLo_le zero_le_one hEnd'.1).1
      rw [hτ1] at h1 h
      simp only [Direction.sign, climbStuck, AircraftSeparatedLo] at h h1 h2 h3
      norm_num at h
      linarith
  | down =>
    rintro (⟨-, hFollow⟩ | ⟨-, hFollow⟩)
    · -- passing below: the strengthening `{down, vloEx}` descends too slowly
      obtain ⟨hn, vn, hEnd⟩ := exists_endpointLo ⟨.down, lower⟩ (vupEx + 1) hτ
      obtain ⟨hn', vn', hEnd'⟩ := exists_endpointLo ⟨.down, vloEx⟩ vn zero_le_one
      have h := hFollow hn vn hEnd 1 hn' hEnd'.1
      have h1 := (displacementLo_le hτ hEnd.1).1
      have h3 := (displacementLo_le zero_le_one hEnd'.1).2
      rw [hτ1] at h1 h
      simp only [Direction.sign, climbStuck, AircraftSeparatedLo] at h h1 h3
      norm_num at h
      linarith
    · -- passing above: the reversal `{up, vupEx}` climbs too slowly
      obtain ⟨hn, vn, hEnd⟩ := exists_endpointUp ⟨.down, upper⟩ (vupEx + 1) hτ
      obtain ⟨hn', vn', hEnd'⟩ := exists_endpointLo ⟨.up, vupEx⟩ vn zero_le_one
      have h := hFollow hn vn hEnd 1 hn' hEnd'.1
      have h1 := le_displacementUp hτ hEnd.1
      have h3 := (displacementLo_le zero_le_one hEnd'.1).2
      rw [hτ1] at h1 h
      simp only [Direction.sign, climbStuck, AircraftSeparatedLo] at h h1 h3
      norm_num at h
      linarith

/-! ## The descending run, for `vloEx < vupEx` -/

/-- Descend towards the reversal target `vupEx` minus one. -/
def descend (vupEx : ℝ) : ConsistentAdvisory := ⟨⟨.down, vupEx - 1, vupEx - 1⟩, le_rfl⟩

/-- The ownship climbs at `vupEx`, the intruder `3` ahead and `3 - 3vupEx + ε` below. -/
def descendStart (vloEx vupEx : ℝ) : Encounter :=
  ⟨3, 3 * vupEx - 3 - margin vloEx vupEx, vupEx⟩

/-- The ownship climbs at `vupEx - 1`, the intruder `2` ahead and `5/2 - 2vupEx + ε` below. -/
def descendStuck (vloEx vupEx : ℝ) : Encounter :=
  ⟨2, 2 * vupEx - 5 / 2 - margin vloEx vupEx, vupEx - 1⟩

/-- `descend` is safeable at `descendStart`: the reversal `{up, vupEx}` passes the intruder by
`2 + ε` above. -/
theorem descendStart_safeable {vloEx vupEx : ℝ} (hne : vloEx ≠ vupEx) :
    (descend vupEx).SafeableFor (descendStart vloEx vupEx) 0 2 1 1 1 horizon 0 vloEx vupEx := by
  have hε := margin_pos hne
  refine Or.inr ⟨fun tn hn hIncl => Or.inl ?_, fun hn vn hEnd t hn' hD => ?_⟩
  · replace hIncl : tn ≤ 1 - 0 := hIncl.1
    change (0 : ℝ) < |3 - 1 * tn|
    exact abs_pos.mpr (by linarith)
  · simp only [Advisory.EndpointUp, Advisory.DisplacementUp, Advisory.shortfallOf, descend,
      TwoSidedAdvisory.upperAdvisory, Direction.sign, descendStart, horizon] at hEnd
    norm_num at hEnd
    obtain ⟨rfl, rfl⟩ := hEnd
    simp only [Advisory.DisplacementLo, Advisory.shortfallOf, descend, ↓reduceIte,
      Direction.sign, displacement] at hD
    norm_num at hD
    change (0 : ℝ) < |3 - 1 * (1 - 0) - 1 * t| ∨
      1 * ((3 * vupEx - 3 - margin vloEx vupEx - (vupEx - 1 + 1 / 2)) - hn') < -2
    by_cases ht : t = 2
    · subst ht
      right
      rcases hD with ⟨-, h, -⟩ | ⟨-, rfl⟩
      · norm_num at h
      · linarith
    · left
      exact abs_pos.mpr fun h => ht (by linarith)

/-- At `descendStuck` no advisory is safeable for a new horizon: the mirror image of
`climbStuck_not_safeable`. -/
theorem descendStuck_not_safeable {vloEx vupEx : ℝ} (hlt : vloEx < vupEx)
    (advisory : TwoSidedAdvisory) :
    ¬ advisory.SafeableFor (descendStuck vloEx vupEx) 0 2 1 1 1 horizon 0 vloEx vupEx := by
  have hε0 := margin_nonneg vloEx vupEx
  have hε1 := margin_le_one vloEx vupEx
  have hεL : margin vloEx vupEx ≤ vupEx - vloEx := by
    have := margin_le_abs vloEx vupEx
    rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub] at this
  have hτ : (0 : ℝ) ≤ horizon.val - 0 := by norm_num [horizon]
  have hτ1 : horizon.val - 0 = 1 := by norm_num [horizon]
  obtain ⟨direction, lower, upper⟩ := advisory
  cases direction with
  | up =>
    rintro (⟨-, hFollow⟩ | ⟨-, hFollow⟩)
    · -- passing above: the strengthening `{up, vloEx}` climbs too slowly
      obtain ⟨hn, vn, hEnd⟩ := exists_endpointLo ⟨.up, lower⟩ (vupEx - 1) hτ
      obtain ⟨hn', vn', hEnd'⟩ := exists_endpointLo ⟨.up, vloEx⟩ vn zero_le_one
      have h := hFollow hn vn hEnd 1 hn' hEnd'.1
      have h1 := (displacementLo_le hτ hEnd.1).1
      have h3 := (displacementLo_le zero_le_one hEnd'.1).2
      rw [hτ1] at h1 h
      simp only [Direction.sign, descendStuck, AircraftSeparatedLo] at h h1 h3
      norm_num at h
      linarith
    · -- passing below: the reversal `{down, vupEx}` descends too slowly
      obtain ⟨hn, vn, hEnd⟩ := exists_endpointUp ⟨.up, upper⟩ (vupEx - 1) hτ
      obtain ⟨hn', vn', hEnd'⟩ := exists_endpointLo ⟨.down, vupEx⟩ vn zero_le_one
      have h := hFollow hn vn hEnd 1 hn' hEnd'.1
      have h1 := le_displacementUp hτ hEnd.1
      have h3 := (displacementLo_le zero_le_one hEnd'.1).2
      rw [hτ1] at h1 h
      simp only [Direction.sign, descendStuck, AircraftSeparatedLo] at h h1 h3
      norm_num at h
      linarith
  | down =>
    rintro (⟨-, hFollow⟩ | ⟨-, hFollow⟩)
    · -- passing below: at most `4 - 2vupEx` lower, `1/2 + ε` short
      obtain ⟨hn, vn, hEnd⟩ := exists_endpointLo ⟨.down, lower⟩ (vupEx - 1) hτ
      obtain ⟨hn', vn', hEnd'⟩ := exists_endpointLo ⟨.down, vloEx⟩ vn zero_le_one
      have h := hFollow hn vn hEnd 1 hn' hEnd'.1
      have h1 := (displacementLo_le hτ hEnd.1).1
      have h2 := endpointLo_velocity_le hEnd
      have h3 := (displacementLo_le zero_le_one hEnd'.1).1
      rw [hτ1] at h1 h2 h
      simp only [Direction.sign, descendStuck, AircraftSeparatedLo] at h h1 h2 h3
      norm_num at h
      linarith
    · -- passing above: the reversal starts a second late
      obtain ⟨hn, vn, hEnd⟩ := exists_endpointUp ⟨.down, upper⟩ (vupEx - 1) hτ
      obtain ⟨hn', vn', hEnd'⟩ := exists_endpointLo ⟨.up, vupEx⟩ vn zero_le_one
      have h := hFollow hn vn hEnd 1 hn' hEnd'.1
      have h1 := le_displacementUp hτ hEnd.1
      have h2 := endpointUp_velocity_ge hτ hEnd
      have h3 := (displacementLo_le zero_le_one hEnd'.1).1
      rw [hτ1] at h1 h
      simp only [Direction.sign, descendStuck, AircraftSeparatedLo] at h h1 h2 h3
      norm_num at h
      linarith

/-! ## The run cannot go on -/

/-- At the end of the horizon a flow has length `0`. -/
theorem flow_at_horizon {vloEx vupEx : ℝ} {encounter : Encounter} {c : ClockedCommand}
    {s : ClockedEncounter} {d : ℝ}
    (h : (s, d) ∈ SetM.run ((model vloEx vupEx).flow () c ⟨encounter, 1⟩ 0)) :
    s = ⟨encounter, 1⟩ ∧ d = 0 := by
  rw [TriggeredModel.flow_def] at h
  simp only [mem_run_bind, mem_run_choose, true_and] at h
  obtain ⟨_, h⟩ := h
  obtain ⟨path, hd, h0, hODE, hDom, hEnd⟩ := mem_evolve_clocked _ _ h
  have hSol := clockedFlight_solution 1 c.a (fun _ => True) encounter 1 path d
    ⟨h0, fun _ _ => trivial, hODE⟩
  have hFinish := (hDom d ⟨hd, le_rfl⟩).1
  rw [hSol d ⟨hd, le_rfl⟩] at hFinish
  have hClock : 1 + d ≤ 1 - 0 := hFinish.1
  have hd0 : d = 0 := le_antisymm (by linarith) hd
  subst hd0
  rw [← hEnd, h0]
  exact ⟨rfl, rfl⟩

/-- At the end of the horizon with no safeable advisory, every cycle keeps the advisory and
takes no time. -/
theorem step_at_horizon {vloEx vupEx : ℝ} {stuck : Encounter}
    (hStuck : ∀ advisory : TwoSidedAdvisory,
      ¬ advisory.SafeableFor stuck 0 2 1 1 1 horizon 0 vloEx vupEx)
    (x : Config Unit ClockedCommand ClockedEncounter) (hx : x.state = ⟨stuck, 1⟩ ∧ x.time = 1) :
    ∀ y ∈ SetM.run ((model vloEx vupEx).step x), y.state = ⟨stuck, 1⟩ ∧ y.time = 1 := by
  obtain ⟨k, c, s, t⟩ := x
  obtain ⟨hs, ht⟩ := hx
  change s = ⟨stuck, 1⟩ at hs
  change t = 1 at ht
  subst hs ht
  intro y hy
  obtain ⟨k, -, c', hc, s', d, hf, rfl⟩ :=
    ((model vloEx vupEx).mem_step_iff_of_no_interrupt rfl _ y).mp hy
  have hClock : c'.clock = 1 := by
    rcases ((mem_clockedController (Safe := fun encounter advisory =>
      advisory.SafeableFor encounter 0 2 1 1 1 horizon 0 vloEx vupEx)).mp hc).1 with
      ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact (hStuck _ h).elim
  obtain ⟨c', clock⟩ := c'
  change clock = 1 at hClock
  subst hClock
  have hf' : (s', d) ∈ SetM.run ((model vloEx vupEx).flow k ⟨c', 1⟩ ⟨stuck, 1⟩ 0) := hf
  obtain ⟨rfl, rfl⟩ := flow_at_horizon hf'
  exact ⟨rfl, add_zero 1⟩

/-- A safeable start whose advisory, followed with acceleration `a` for the whole horizon, ends
where no advisory is safeable: Model 5 is not `Verified`. -/
theorem not_verified_of_stuck {vloEx vupEx a a' : ℝ} {advisory : ConsistentAdvisory}
    {start stuck : Encounter}
    (hStart : advisory.SafeableFor start 0 2 1 1 1 horizon 0 vloEx vupEx)
    (hFollow : ∀ t ∈ Set.Icc (0 : ℝ) 1, advisory.IsSatisfied (start.v + a * t) a 1 1)
    (hEnd : flightAt 1 a start 1 = stuck)
    (hStuck : ∀ advisory : TwoSidedAdvisory,
      ¬ advisory.SafeableFor stuck 0 2 1 1 1 horizon 0 vloEx vupEx)
    (hKeep : advisory.IsSatisfied stuck.v a' 1 1) :
    ¬ (model vloEx vupEx).Verified
      (pre := fun x =>
        Region vloEx vupEx x.command.advisory x.state)
      (post := fun x =>
        Safe vloEx vupEx x.command.advisory x.state) := by
  intro hVerified
  let initial : Config Unit ClockedCommand ClockedEncounter :=
    ⟨(), ⟨⟨advisory, a⟩, 0⟩, ⟨start, 0⟩, 0⟩
  let atHorizon : Config Unit ClockedCommand ClockedEncounter :=
    ⟨(), ⟨⟨advisory, a⟩, 0⟩, ⟨stuck, 1⟩, 1⟩
  -- the pilot follows the advisory for the whole horizon
  have hc : (⟨⟨advisory, a⟩, 0⟩ : ClockedCommand) ∈
      SetM.run ((model vloEx vupEx).controller () initial.command initial.state initial.time) := by
    refine (mem_clockedController (Safe := fun encounter advisory =>
      advisory.SafeableFor encounter 0 2 1 1 1 horizon 0 vloEx vupEx)).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
    have h := hFollow 0 ⟨le_rfl, zero_le_one⟩
    rwa [mul_zero, add_zero] at h
  have hStep := (model vloEx vupEx).mem_step_of_evolution initial (Set.mem_singleton _) hc
    zero_le_one () (clockedFlight_isEvolution 1 a _ start 0 1 fun _ _ => trivial)
    (fun t ht => ⟨by change 0 + t ≤ 1 - 0; linarith [ht.2], hFollow t ht⟩)
  have hRun : atHorizon ∈ SetM.run ((model vloEx vupEx).program initial) := by
    have hEq : (⟨(), ⟨⟨advisory, a⟩, 0⟩, ⟨flightAt 1 a start 1, 0 + 1⟩, initial.time + 1⟩ :
        Config Unit ClockedCommand ClockedEncounter) = atHorizon := by
      change (⟨(), ⟨⟨advisory, a⟩, 0⟩, ⟨flightAt 1 a start 1, 0 + 1⟩, 0 + 1⟩ :
        Config Unit ClockedCommand ClockedEncounter) = atHorizon
      rw [hEnd, zero_add]
    rw [← hEq]
    exact (model vloEx vupEx).mem_program_step
      ((model vloEx vupEx).mem_program_self initial) hStep
  -- there, keeping the advisory allows no flow of positive length
  have hTimeLockFree := hVerified.timeLockFree initial ⟨zero_le_one, hStart⟩ atHorizon hRun
  have hKept : (⟨⟨advisory, a'⟩, 1⟩ : ClockedCommand) ∈
      SetM.run ((model vloEx vupEx).controller () atHorizon.command atHorizon.state
        atHorizon.time) :=
    (mem_clockedController (Safe := fun encounter advisory =>
      advisory.SafeableFor encounter 0 2 1 1 1 horizon 0 vloEx vupEx)).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, hKeep⟩
  obtain ⟨y, hy, hT⟩ := (hTimeLockFree () (Set.mem_singleton _) _ hKept).1 1
  simp only [mem_run_bind] at hy
  obtain ⟨⟨s, d⟩, hf, hy⟩ := hy
  obtain ⟨rfl, rfl⟩ := flow_at_horizon (encounter := stuck) hf
  have hTime := ((model vloEx vupEx).program_invariant
    (fun y => y.state = ⟨stuck, 1⟩ ∧ y.time = 1) (step_at_horizon hStuck) _
    ⟨rfl, add_zero 1⟩ y hy).2
  change (1 : ℝ) + 1 ≤ y.time at hT
  linarith

/-- Theorem 5 is not `Verified` for any targets `vloEx ≠ vupEx`: with the constants of `model`,
which meet `Bounds`, a run from the safeable region stops in time. -/
theorem safeable_not_verified {vloEx vupEx : ℝ} (hne : vloEx ≠ vupEx) :
    ¬ (model vloEx vupEx).Verified
      (pre := fun x =>
        Region vloEx vupEx x.command.advisory x.state)
      (post := fun x =>
        Safe vloEx vupEx x.command.advisory x.state) := by
  rcases hne.lt_or_gt with hlt | hlt
  · refine not_verified_of_stuck (a := -1) (a' := 0) (descendStart_safeable hne) ?_ ?_
      (descendStuck_not_safeable hlt) ?_
    · intro t ht
      refine ⟨Or.inr (by norm_num [descend, TwoSidedAdvisory.lowerAdvisory, Direction.sign]),
        Or.inl ⟨?_, by norm_num [descend, TwoSidedAdvisory.upperAdvisory, Direction.sign]⟩⟩
      simp only [descend, TwoSidedAdvisory.upperAdvisory, Direction.sign, descendStart]
      linarith [ht.2]
    · simp only [flightAt, descendStart, descendStuck, Encounter.mk.injEq]
      refine ⟨by norm_num, by ring, by ring⟩
    · exact ⟨Or.inl (by norm_num [descend, TwoSidedAdvisory.lowerAdvisory, descendStuck]),
        Or.inr (by norm_num [descend, TwoSidedAdvisory.upperAdvisory, Direction.sign])⟩
  · refine not_verified_of_stuck (a := 1) (a' := 0) (climbStart_safeable hne) ?_ ?_
      (climbStuck_not_safeable hlt) ?_
    · intro t ht
      refine ⟨Or.inr (by norm_num [climb, TwoSidedAdvisory.lowerAdvisory, Direction.sign]),
        Or.inl ⟨?_, by norm_num [climb, TwoSidedAdvisory.upperAdvisory, Direction.sign]⟩⟩
      simp only [climb, TwoSidedAdvisory.upperAdvisory, Direction.sign, climbStart]
      linarith [ht.2]
    · simp only [flightAt, climbStart, climbStuck, Encounter.mk.injEq]
      refine ⟨by norm_num, by ring, by ring⟩
    · exact ⟨Or.inl (by norm_num [climb, TwoSidedAdvisory.lowerAdvisory, climbStuck]),
        Or.inr (by norm_num [climb, TwoSidedAdvisory.upperAdvisory, Direction.sign])⟩

end ACASX.Structured.SafeableTimeLock
