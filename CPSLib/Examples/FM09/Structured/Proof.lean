import CPSLib.Examples.FM09.Structured.Model
import CPSLib.Examples.FM09.Lemmas
import CPSLib.Stdlib.ModelFacts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Roundabout Collision Avoidance Case Study (FM09): proofs of the claims of the hybrid models

This file imports the hybrid models and the shared lemmas (`CPSLib.Examples.FM09.Lemmas`), not
`Challenge.lean`, and proves the claims of NTRM:
- `ntrm_safety`: the safety argument (`TriggeredModel.Safety`) with pairwise separation as the
  invariant. Free flight keeps it by its evolution domain. A roundabout keeps it because its
  entry makes every velocity tangential (`entryNtrm`), and circling around a common center keeps
  every distance (`circ_many_safe`).
- `ntrm_timeLockFree`: every decision can start its flow, since a run keeps the fleet separated, and
  a roundabout with angular velocity `0` stops every aircraft and gains any time
  (`stopped_step`).
- `ntrm_verified` assembles the claim.

The claims of FTRM, for two aircraft:
- `ftrm_safety`: the safety argument with an invariant per phase (`FtrmInv`). Free flight keeps
  the separation by its domain. The entry keeps two conserved quantities of the paper's proof
  (`EntryGeometry`): the entry circle of each aircraft touches the roundabout, and the relative
  motion keeps the aircraft separated. So both reach the roundabout with tangential velocities.
  The circle keeps every distance. The exit starts with the aircraft not approaching each other,
  and straight flight keeps them so (`ExitGeometry`).
- `ftrm_stuck` and `ftrm_not_verified`: two aircraft on parallel courses in opposite directions
  at the boundary of far separation (`passing`). Every free flow takes no time, since the
  squared distance starts to decrease whatever the turn rates (`free_flow_stuck`), and `agree`
  finds no center ahead of both (`passing_not_negotiable`). So every cycle ends where it starts
  (`stuck_step`).

The sanity claims (`CanReach`, `ControllerNeeded`) are proved in `Sanity/Proof.lean`.
-/

noncomputable section

open CPSLib
open Std.WP
open scoped RealInnerProductSpace

namespace FM09.Structured

open TwoAircraft

/-! ## Specifications -/

/-- Pairwise separation `S(p)` of the fleet (Eq. (1)), under any advisory. -/
def Separation (n : ℕ) (p : ℝ) {A : Type} : Config (TurnRates n) A (xd n) → Prop
  | ⟨_, _, (x, _), _⟩ => SeparatedMany p x

/-- FTRM starts in free flight: the aircraft are separated, and the radius of the last roundabout
is not negative. -/
def FtrmStart (p : ℝ) : Config (TurnRates 2) FtrmAdvisory (xd 2) → Prop
  | ⟨_, .free r, (x, _), _⟩ => 0 ≤ r ∧ SeparatedMany p x
  | ⟨_, .entry _, _, _⟩ => False
  | ⟨_, .circle _, _, _⟩ => False
  | ⟨_, .exit _, _, _⟩ => False

/-- The paper's precondition of Theorem 1 (`ψ` in Fig. 10): free flight with equal speeds, a
positive radius and far separation. -/
def FtrmFarStart (p : ℝ) : Config (TurnRates 2) FtrmAdvisory (xd 2) → Prop
  | ⟨_, .free r, (x, d), _⟩ => 0 < r ∧ EqualSpeeds d ∧ SeparatedMany (far p r) x
  | ⟨_, .entry _, _, _⟩ => False
  | ⟨_, .circle _, _, _⟩ => False
  | ⟨_, .exit _, _, _⟩ => False

/-! ## Configurations -/

/-- Aircraft `i` at `(i * |p|, 0)`: a fleet in a row, every two at least `|p|` apart. -/
def row (n : ℕ) (p : ℝ) : Fin n → Vec2 := fun i => !₂[(i : ℕ) * |p|, 0]

theorem row_separated (n : ℕ) (p : ℝ) : SeparatedMany p (row n p) := by
  intro i j hij
  have hgap : (1 : ℝ) ≤ (((i : ℕ) : ℝ) - (j : ℕ)) ^ 2 := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      nlinarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      nlinarith
  have hnorm : ‖row n p i - row n p j‖ ^ 2 = (((i : ℕ) : ℝ) - (j : ℕ)) ^ 2 * p ^ 2 := by
    simp only [row, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
    rw [← sq_abs p]
    ring
  change p ^ 2 ≤ ‖row n p i - row n p j‖ ^ 2
  rw [hnorm]
  nlinarith [sq_nonneg p]

/-! ## Flows -/

/-- A flow of the plant together with the clock is a flow of the plant, in any domain. -/
theorem mem_evolve_unclocked {D S : Type} [Evolvable D S] (ode : D) (dom : S × ℝ → Prop)
    {s s' : S} {d : ℝ} (h : (s', d) ∈ SetM.run (evolve (ode, timeODE) dom (s, 0))) :
    s' ∈ SetM.run (evolve ode (fun _ => True) s) := by
  obtain ⟨d', hd, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp h
  exact (mem_evolve_iff _ _ _ _).mpr ⟨d', hd, fun τ => (traj τ).1,
    ⟨congrArg Prod.fst hEvol.1, fun _ _ => trivial, hEvol.2.2.1⟩, congrArg Prod.fst hEnd⟩

/-! ## NTRM: safety -/

/-- The safety argument of NTRM: every flow after a decision keeps the fleet separated. -/
theorem ntrm_safety (p : ℝ) (n : ℕ) :
    (ntrm p n).Safety (fun _ _ s => match s with | (x, _) => SeparatedMany p x) := by
  refine { environment := fun _ _ _ h _ _ => h, controller := ?_ }
  intro k c s t hs advisory _
  obtain ⟨x, d⟩ := s
  rintro ⟨⟩ ⟨s₀, d₀⟩ ⟨rfl, rfl⟩ ⟨s', d'⟩ hs'
  cases advisory with
  | free => exact (SemanticODE.evolveSemantic_domain_at_end _ _ hs').1
  | roundabout ω c =>
    exact circ_many_safe p ω c _ x (entryNtrm ω c x) ⟨fun _ => rfl, hs⟩ s'
      (mem_evolve_unclocked _ _ hs')

/-- Every run from a separated fleet keeps it separated. -/
theorem ntrm_safe (p : ℝ) (n : ℕ) :
    ∀ x, Separation n p x → ∀ y ∈ SetM.run ((ntrm p n).program x), Separation n p y := by
  intro x hx y hy
  have h := (ntrm_safety p n).ensures x (by obtain ⟨_, _, ⟨_, _⟩, _⟩ := x; exact hx) y hy
  obtain ⟨_, _, ⟨_, _⟩, _⟩ := y
  exact h

/-! ## NTRM: runs continue -/

/-- A roundabout with angular velocity `0` stops every aircraft, and the fleet then stays where it
is for any time `τ`. -/
theorem stopped_step (p : ℝ) (n : ℕ) (y : Config (TurnRates n) NtrmAdvisory (xd n))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ z ∈ SetM.run ((ntrm p n).step y), z.command = .roundabout 0 0 ∧ z.time = y.time + τ := by
  obtain ⟨k, c, ⟨x, d⟩, t⟩ := y
  refine ⟨⟨k, .roundabout 0 0, (x, 0), t + τ⟩, ?_, rfl, rfl⟩
  have hstep := (ntrm p n).mem_step_of_evolution ⟨k, c, (x, d), t⟩ (k := k)
    (c := .roundabout 0 0) (by setm_mem) (by setm_mem) hτ ()
    (traj := fun _ => (x, 0)) ?_ (fun _ _ => trivial)
  · exact hstep
  refine ⟨?_, fun _ _ => trivial, ?_⟩
  · simp only [ntrm, Prod.mk.injEq, true_and]
    funext i
    simp [entryNtrm]
  · intro t' _
    convert (hasDerivWithinAt_const t' _ ((x, 0) : xd n)) using 1
    simp [ntrmPlant, flightQODE]
    rfl

/-- From every configuration a run gains one unit of time. -/
theorem ntrm_gain (p : ℝ) (n : ℕ) :
    ∀ x : Config (TurnRates n) NtrmAdvisory (xd n), (ntrmPlant n).domain x.context x.state →
      ∃ y ∈ SetM.run ((ntrm p n).program x), x.time + 1 ≤ y.time := by
  intro x _
  obtain ⟨z, hz, _, hTime⟩ := stopped_step p n x zero_le_one
  exact ⟨z, (ntrm p n).mem_program_step ((ntrm p n).mem_program_self x) hz, hTime.ge⟩

/-- On every run from a separated fleet, whatever is decided can be carried out, and the run can
go on past every time. -/
theorem ntrm_timeLockFree (p : ℝ) (n : ℕ) :
    ∀ x, Separation n p x → ∀ y ∈ SetM.run ((ntrm p n).program x),
      (ntrm p n).TimeLockFree y := by
  intro x hx y hy
  have hSep := ntrm_safe p n x hx y hy
  refine (ntrm p n).timeLockFree_of_uniform one_pos (ntrm_gain p n) ?_
  refine (ntrm p n).ready_of_no_interrupt rfl fun k _ c _ => ?_
  rw [TriggeredModel.flow_nonempty_iff]
  refine ⟨⟨(), ?_⟩, trivial⟩
  obtain ⟨k', c', ⟨x', d'⟩, t'⟩ := y
  cases c with
  | free => exact hSep
  | roundabout ω c => trivial

/-! ## NTRM: claims -/

theorem ntrm_verified (p : ℝ) (hp : 0 < p) (n : ℕ) (hn : 2 ≤ n) :
    (ntrm p n).Verified (Separation n p) (Separation n p) where
  safe := ntrm_safe p n
  timeLockFree := ntrm_timeLockFree p n
  nontrivial := by
    refine ⟨⟨fun _ => 0, .free, (row n p, fun _ => 0), 0⟩,
      ⟨fun _ => 0, .free, (fun _ => 0, fun _ => 0), 0⟩, row_separated n p, ?_⟩
    intro h
    have h01 := h ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    simp only [Separated, sub_self, norm_zero] at h01
    nlinarith

/-! ## FTRM: geometry of the phases -/

/-- A fleet evolution projects to the flight of each aircraft. -/
theorem flight_many_single {n : ℕ} (ω : Fin n → ℝ) (domain : xd n → Prop)
    (x d : Fin n → Vec2) (i : Fin n) (res : xd n)
    (hrun : res ∈ SetM.run (evolve (flightQODE ω) domain (x, d))) :
    (res.1 i, res.2 i) ∈ SetM.run (evolve (F (ω i)) (fun _ => True) (x i, d i)) := by
  apply (evolveSemantic_spec (Evolvable.denotation (flightQODE ω)) domain (x, d)).le_wp
    ?_ res hrun
  intro duration hduration trajectory hevolution
  apply SemanticODE.mem_evolveSemantic _ _ _ duration
    (fun t => ((trajectory t).1 i, (trajectory t).2 i)) hduration
  refine ⟨by simp only [hevolution.1], fun _ _ => trivial, ?_⟩
  intro t ht
  have hx := OdeDeriv.hasDerivWithinAt_fst (hevolution.2.2 t ht)
  have hd := OdeDeriv.hasDerivWithinAt_snd (hevolution.2.2 t ht)
  exact (OdeDeriv.hasDerivWithinAt_apply i hx).prodMk (OdeDeriv.hasDerivWithinAt_apply i hd)

/-- The outcome of a negotiation (`agree`). -/
theorem negotiated_of_agree {p ω r : ℝ} {c : Vec2} {x d : Fin 2 → Vec2}
    (h : (ω, c, r) ∈ SetM.run (agreeFtrm p x d)) :
    0 < r ∧ ConditionC r c x d ∧ SeparatedMany (far p r) x ∧ ∀ i, (r * ω) ^ 2 = ‖d i‖ ^ 2 := by
  simp only [agreeFtrm, mem_run_bind] at h
  obtain ⟨c', -, r', hr', _, hC, h⟩ := h
  by_cases hfar : SeparatedMany (far p r') x
  · rw [ite_eq_left hfar, mem_run_bind] at h
    obtain ⟨ω', -, h⟩ := h
    by_cases hs : ∀ i, (r' * ω') ^ 2 = ‖d i‖ ^ 2
    · rw [ite_eq_left hs, mem_run_pure, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hr', hC, hfar, hs⟩
    · rw [ite_eq_right hs, mem_run_bind] at h
      obtain ⟨_, h, _⟩ := h
      exact h.elim
  · rw [ite_eq_right hfar, mem_run_bind] at h
    obtain ⟨_, h, _⟩ := h
    exact h.elim

/-- What an entry keeps from its negotiation (Section 6): the entry circle of each aircraft
touches the roundabout (`entryCircleInvariant`), and the relative motion keeps the aircraft at
least `p` apart (`relativeEntryInvariant`). Both are conserved by the entry's flight. -/
def EntryGeometry (p ω r : ℝ) (c : Vec2) : xd 2 → Prop
  | (x, d) => 0 < r ∧ ω ≠ 0 ∧ (∀ i, entryCircleInvariant r ω c (x i, d i) = 0) ∧
      ∃ q, p ^ 2 ≤ q ∧ relativeEntryInvariant q ω (x 0, d 0, x 1, d 1) = 0

theorem entryGeometry_of_negotiated {p ω r : ℝ} {c : Vec2} {x d : Fin 2 → Vec2} (hp : 0 ≤ p)
    (h : 0 < r ∧ ConditionC r c x d ∧ SeparatedMany (far p r) x ∧
      ∀ i, (r * ω) ^ 2 = ‖d i‖ ^ 2) :
    EntryGeometry p ω r c (x, d) := by
  obtain ⟨hr, hC, hfar, hs⟩ := h
  obtain ⟨h0, l0, hl0, hx0⟩ := hC 0
  obtain ⟨h1, l1, hl1, hx1⟩ := hC 1
  have hpair : C r (x 0) (d 0) (x 1) (d 1) c := ⟨h0, l0, hl0, hx0, h1, l1, hl1, hx1⟩
  have hde : ‖d 1‖ = ‖d 0‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hs 1).symm.trans (hs 0))
  obtain ⟨l, -, hxc, hyc, hsq⟩ := entry_common_heading r ω c (x 0) (d 0) (x 1) (d 1) hr hpair
    (hs 0) hde
  have hω : ω ≠ 0 := by
    rintro rfl
    norm_num at hsq
  have hpos : x 0 - x 1 = -(l • (d 0 - d 1)) := by
    calc
      _ = (x 0 + l • d 0) - (x 1 + l • d 1) - l • (d 0 - d 1) := by rw [smul_sub]; abel
      _ = _ := by rw [hxc, hyc, sub_self, zero_sub]
  refine ⟨hr, hω, fun i => entryCircleInvariant_initial r ω (x i) (d i) c (hC i).1 (hC i).2 (hs i),
    ‖x 0 - x 1‖ ^ 2 / 3, ?_, relativeEntryInvariant_initial l ω _ _ _ _ hpos hsq⟩
  have := negotiated_entry_margin p r c (x 0) (d 0) (x 1) (d 1) hp hr.le hpair
    (hfar 0 1 (by decide))
  linarith

theorem entryGeometry_flow {p ω r : ℝ} {c : Vec2} {x d x' d' : Fin 2 → Vec2}
    (h : EntryGeometry p ω r c (x, d))
    (hrun : (x', d') ∈
      SetM.run (evolve (flightQODE (fun _ : Fin 2 => -ω)) (fun _ => True) (x, d))) :
    EntryGeometry p ω r c (x', d') := by
  obtain ⟨hr, hω, hcirc, q, hq, hrel⟩ := h
  refine ⟨hr, hω, fun i => ?_, q, hq, ?_⟩
  · exact dIeq (ode := F (-ω)) (domain := fun _ => True)
      (pre := fun st => entryCircleInvariant r ω c st = 0) _ (fun _ => 0)
      (entryCircleInvariant_hasPrime r ω c) (fun _ h => h) (fun _ _ => rfl)
      (x i, d i) (hcirc i) (x' i, d' i) (flight_many_single (fun _ => -ω) _ x d i (x', d') hrun)
  · exact dIeq (ode := flight (-ω) (-ω)) (domain := fun _ => True)
      (pre := fun st => relativeEntryInvariant q ω st = 0) _ (fun _ => 0)
      (relativeEntryInvariant_hasPrime q ω _) (fun _ h => h) (fun _ _ => rfl)
      (x 0, d 0, x 1, d 1) hrel _ (flight_many_pair (fun _ => -ω) _ x d 0 1 (x', d') hrun)

theorem separatedMany_two {p : ℝ} {x : Fin 2 → Vec2} (h : Separated p (x 0) (x 1)) :
    SeparatedMany p x := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h
  · change p ^ 2 ≤ ‖x 1 - x 0‖ ^ 2
    rw [norm_sub_rev]
    exact h
  · exact absurd rfl hij

theorem entryGeometry_separated {p ω r : ℝ} {c : Vec2} {x d : Fin 2 → Vec2}
    (h : EntryGeometry p ω r c (x, d)) : SeparatedMany p x := by
  obtain ⟨-, hω, -, q, hq, hrel⟩ := h
  change ‖d 0 - d 1 - ω • perp (x 0 - x 1)‖ ^ 2 -
    2 * ω ^ 2 * (‖x 0 - x 1‖ ^ 2 - q) = 0 at hrel
  have hprod : 0 ≤ 2 * ω ^ 2 * (‖x 0 - x 1‖ ^ 2 - q) := by
    rw [← sub_eq_zero.mp hrel]
    exact sq_nonneg _
  have hgap := nonneg_of_mul_nonneg_right hprod (by positivity)
  apply separatedMany_two
  change p ^ 2 ≤ ‖x 0 - x 1‖ ^ 2
  linarith

theorem entryGeometry_tangent {p ω r : ℝ} {c : Vec2} {x d : Fin 2 → Vec2}
    (h : EntryGeometry p ω r c (x, d)) (hradius : ∀ i, ‖x i - c‖ ^ 2 = r ^ 2) :
    RMany ω c x d := by
  obtain ⟨-, -, hcirc, -⟩ := h
  intro i
  have hi := hcirc i
  change ‖d i - ω • perp (x i - c)‖ ^ 2 - 2 * ω ^ 2 * (‖x i - c‖ ^ 2 - r ^ 2) = 0 at hi
  rw [hradius i, sub_self, mul_zero, sub_zero] at hi
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hi))

/-- The geometry of the exit (Eqs. (10)–(11)): the aircraft are separated and do not approach
each other. Straight flight keeps it. -/
def ExitGeometry (p : ℝ) : xd 2 → Prop
  | (x, d) => ∀ i j, i ≠ j → Separated p (x i) (x j) ∧ 0 ≤ ⟪x i - x j, d i - d j⟫

theorem exitGeometry_flow {p : ℝ} {x d x' d' : Fin 2 → Vec2} (h : ExitGeometry p (x, d))
    (hrun : (x', d') ∈
      SetM.run (evolve (flightQODE (fun _ : Fin 2 => 0)) (fun _ => True) (x, d))) :
    ExitGeometry p (x', d') := by
  intro i j hij
  obtain ⟨hsep, hinner⟩ := h i j hij
  have hpair := flight_many_pair (fun _ => 0) _ x d i j (x', d') hrun
  have hI : (fun st => 0 ≤ exitInner st)
      [[evolve (flight 0 0) (fun _ => True)]] (fun st => exitInner st ≥ 0) :=
    dIge exitInner (fun (_, d, _, e) => ‖d - e‖ ^ 2) (exitInner_hasPrime _) (fun _ h => h)
      (fun _ _ => sq_nonneg _)
  have hS : (fun st => 0 ≤ exitInner st ∧ 0 ≤ separationGap p st)
      [[evolve (flight 0 0) (fun _ => True)]] (fun st => separationGap p st ≥ 0) := by
    apply dC (cut := fun st => 0 ≤ exitInner st)
    · exact dIge exitInner (fun (_, d, _, e) => ‖d - e‖ ^ 2) (exitInner_hasPrime _)
        (fun _ h => h.1) (fun _ _ => sq_nonneg _)
    · apply dIge (separationGap p) (fun st => 2 * exitInner st)
      · exact exitGap_hasPrime p _
      · exact fun _ h => h.2
      · intro st h
        exact mul_nonneg (by norm_num) h.2
  have hS' := hS (x i, d i, x j, d j) ⟨hinner, sub_nonneg.mpr hsep⟩ (x' i, d' i, x' j, d' j) hpair
  have hI' := hI (x i, d i, x j, d j) hinner (x' i, d' i, x' j, d' j) hpair
  exact ⟨sub_nonneg.mp hS', hI'⟩

theorem exitGeometry_of_circle {p ω : ℝ} {c : Vec2} {x d : Fin 2 → Vec2}
    (hR : RMany ω c x d) (hsep : SeparatedMany p x) : ExitGeometry p (x, d) := by
  intro i j hij
  refine ⟨hsep i j hij, ?_⟩
  rw [R_relative ω c (x i) (d i) (x j) (d j) ⟨hR i, hR j⟩, real_inner_smul_right,
    inner_perp_self, mul_zero]

theorem circle_flow {p ω : ℝ} {c : Vec2} {x d x' d' : Fin 2 → Vec2}
    (hR : RMany ω c x d) (hsep : SeparatedMany p x)
    (hrun : (x', d') ∈
      SetM.run (evolve (flightQODE (fun _ : Fin 2 => ω)) (fun _ => True) (x, d))) :
    RMany ω c x' d' ∧ SeparatedMany p x' := by
  refine ⟨fun i => ?_, circ_many_safe p ω c _ x d ⟨hR, hsep⟩ (x', d') hrun⟩
  exact (R_preserved ω c (fun _ => True) (x i, d i, x i, d i) ⟨hR i, hR i⟩
    (x' i, d' i, x' i, d' i) (flight_many_pair (fun _ => ω) _ x d i i (x', d') hrun)).1

/-! ## FTRM: safety -/

/-- The invariant of FTRM, by phase. In free flight the aircraft are separated. The entry keeps
the geometry of its negotiation. On the circle the velocities are tangential, and in the exit the
aircraft do not approach each other. -/
def FtrmInv (p : ℝ) : FtrmAdvisory → xd 2 → Prop
  | .free r, (x, _) => 0 ≤ r ∧ SeparatedMany p x
  | .entry ⟨ω, r, c⟩, s => EntryGeometry p ω r c s
  | .circle ⟨ω, r, c⟩, (x, d) => 0 < r ∧ ω ≠ 0 ∧ RMany ω c x d ∧ SeparatedMany p x
  | .exit ⟨_, r, _⟩, s => 0 < r ∧ ExitGeometry p s

theorem ftrmInv_separated {p : ℝ} {a : FtrmAdvisory} {x d : Fin 2 → Vec2}
    (h : FtrmInv p a (x, d)) : SeparatedMany p x := by
  rcases a with r | ⟨ω, r, c⟩ | ⟨ω, r, c⟩ | ⟨ω, r, c⟩
  · exact h.2
  · exact entryGeometry_separated h
  · exact h.2.2.2
  · exact fun i j hij => (h.2 i j hij).1

/-- Every flow keeps the invariant of its phase. -/
theorem ftrm_flow (p : ℝ) (hp : 0 < p) (k : TurnRates 2) (a : FtrmAdvisory) (s : xd 2)
    (h : FtrmInv p a s) : (ftrm p).StaysIn (FtrmInv p a) k a s := by
  obtain ⟨x, d⟩ := s
  rintro ⟨⟩ ⟨s₀, d₀⟩ ⟨rfl, rfl⟩ ⟨⟨x', d'⟩, t'⟩ hs'
  rcases a with r | ⟨ω, r, c⟩ | ⟨ω, r, c⟩ | ⟨ω, r, c⟩
  · have hdom := (SemanticODE.evolveSemantic_domain_at_end _ _ hs').1
    exact ⟨h.1, fun i j hij => separated_of_far p r _ _ hp.le h.1 (hdom i j hij)⟩
  · exact entryGeometry_flow h (mem_evolve_unclocked _ _ hs')
  · obtain ⟨hr, hω, hR, hsep⟩ := h
    exact ⟨hr, hω, circle_flow hR hsep (mem_evolve_unclocked _ _ hs')⟩
  · exact ⟨h.1, exitGeometry_flow h.2 (mem_evolve_unclocked _ _ hs')⟩

/-- Every decision keeps the invariant, for the phase it chooses. -/
theorem ftrm_decide (p : ℝ) (hp : 0 < p) (a : FtrmAdvisory) (s : xd 2)
    (h : FtrmInv p a s) (a' : FtrmAdvisory) (ha' : a' ∈ SetM.run (nextPhase p a s)) :
    FtrmInv p a' s := by
  obtain ⟨x, d⟩ := s
  have hneg : a' ∈ SetM.run (negotiate p x d) → FtrmInv p a' (x, d) := by
    intro hn
    simp only [negotiate, mem_run_bind, mem_run_pure, Prod.exists] at hn
    obtain ⟨ω', c', r', hagree, rfl⟩ := hn
    exact entryGeometry_of_negotiated hp.le (negotiated_of_agree hagree)
  rcases a with r | ⟨ω, r, c⟩ | ⟨ω, r, c⟩ | ⟨ω, r, c⟩
  · exact hneg ha'
  · simp only [nextPhase] at ha'
    by_cases hrad : ∀ i, ‖x i - c‖ ^ 2 = r ^ 2
    · rw [ite_eq_left hrad, mem_run_pure] at ha'
      subst ha'
      exact ⟨h.1, h.2.1, entryGeometry_tangent h hrad, entryGeometry_separated h⟩
    · rw [ite_eq_right hrad, mem_run_bind] at ha'
      obtain ⟨_, h', _⟩ := ha'
      exact h'.elim
  · simp only [nextPhase, mem_run_pure] at ha'
    subst ha'
    exact ⟨h.1, exitGeometry_of_circle h.2.2.1 h.2.2.2⟩
  · simp only [nextPhase, mem_run_orElse] at ha'
    rcases ha' with hn | hfree
    · exact hneg hn
    · by_cases hfar : SeparatedMany (far p r) x
      · rw [ite_eq_left hfar, mem_run_pure] at hfree
        subst hfree
        exact ⟨h.1.le, fun i j hij => (h.2 i j hij).1⟩
      · rw [ite_eq_right hfar, mem_run_bind] at hfree
        obtain ⟨_, h', _⟩ := hfree
        exact h'.elim

theorem ftrm_safety (p : ℝ) (hp : 0 < p) :
    (ftrm p).Safety (fun _ a s => FtrmInv p a s) := by
  refine { environment := fun _ _ _ h _ _ => h, controller := ?_ }
  intro k a s t h a' ha'
  apply ftrm_flow p hp k a' s
  rcases (mem_run_orElse _ _ _).mp ha' with hkeep | hnext
  · rw [mem_run_pure] at hkeep
    rw [hkeep]
    exact h
  · exact ftrm_decide p hp a s h a' hnext

theorem ftrmInv_of_start {p : ℝ} {x : Config (TurnRates 2) FtrmAdvisory (xd 2)}
    (hx : FtrmStart p x) : FtrmInv p x.command x.state := by
  obtain ⟨k, a, ⟨xs, ds⟩, t⟩ := x
  rcases a with r | _ | _ | _
  · exact hx
  all_goals exact hx.elim

theorem ftrm_safe (p : ℝ) (hp : 0 < p) :
    ∀ x, FtrmStart p x → ∀ y ∈ SetM.run ((ftrm p).program x), Separation 2 p y := by
  intro x hx y hy
  have hinv := (ftrm_safety p hp).ensures x (ftrmInv_of_start hx) y hy
  obtain ⟨k', a', ⟨x', d'⟩, t'⟩ := y
  exact ftrmInv_separated hinv

/-! ## FTRM: a run can be stuck -/

theorem norm_vec2_sq (a b : ℝ) : ‖!₂[a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- A function at its minimum on `[0, τ]` at `0` does not start to decrease. -/
theorem nonneg_deriv_of_start_min {g : ℝ → ℝ} {g' τ : ℝ} (hτ : 0 < τ)
    (hg : HasDerivWithinAt g g' (Set.Icc 0 τ) 0) (hmin : ∀ t ∈ Set.Icc 0 τ, g 0 ≤ g t) :
    0 ≤ g' := by
  have hcone : τ - 0 ∈ posTangentConeAt (Set.Icc 0 τ) (0 : ℝ) :=
    sub_mem_posTangentConeAt_of_segment_subset (segment_eq_Icc hτ.le ▸ Set.Subset.rfl)
  have hmin' : IsLocalMinOn g (Set.Icc 0 τ) 0 := IsMinOn.isLocalMinOn fun t ht => hmin t ht
  have h := hmin'.hasFDerivWithinAt_nonneg hg hcone
  simp only [sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h hτ

/-- Free flight cannot leave a state at the boundary of far separation where the aircraft
approach each other: every flow of it takes no time. -/
theorem free_flow_stuck {p r : ℝ} {x d : Fin 2 → Vec2} (hb : ‖x 0 - x 1‖ ^ 2 = far p r ^ 2)
    (happ : ⟪x 0 - x 1, d 0 - d 1⟫ < 0) (k : TurnRates 2) {s : xd 2} {t : ℝ}
    (h : (s, t) ∈ SetM.run ((ftrm p).flow k (.free r) (x, d) 0)) : s = (x, d) ∧ t = 0 := by
  rw [TriggeredModel.flow_def] at h
  simp only [mem_run_bind, mem_run_choose, true_and] at h
  obtain ⟨_, h⟩ := h
  obtain ⟨τ, hτ, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp h
  rcases hτ.eq_or_lt with h0 | hpos
  · subst h0
    rw [hEvol.1] at hEnd
    exact ⟨(Prod.ext_iff.mp hEnd).1.symm, (Prod.ext_iff.mp hEnd).2.symm⟩
  exfalso
  have hx := OdeDeriv.hasDerivWithinAt_fst (hEvol.2.2.1 0 ⟨le_rfl, hpos.le⟩)
  have hgap := ((OdeDeriv.hasDerivWithinAt_apply 0 hx).sub
    (OdeDeriv.hasDerivWithinAt_apply 1 hx)).norm_sq
  have h0 : traj 0 = ((x, d), 0) := hEvol.1
  have key := nonneg_deriv_of_start_min hpos hgap (fun u hu => by
    have hdom : SeparatedMany (far p r) (traj u).1.1 := (hEvol.2.1 u hu).1
    simp only [Pi.sub_apply, h0]
    rw [hb]
    exact hdom 0 1 (by decide))
  simp only [h0, Pi.sub_apply] at key
  change 0 ≤ 2 * ⟪x 0 - x 1, d 0 - d 1⟫ at key
  linarith

/-- Two aircraft on parallel courses in opposite directions, `f` apart and approaching each
other. -/
def passing (f : ℝ) : xd 2 :=
  (![!₂[0, 0], !₂[3 / 5 * f, 4 / 5 * f] ], ![!₂[1, 0], !₂[-1, 0] ])

theorem passing_dist (f : ℝ) : ‖(passing f).1 0 - (passing f).1 1‖ ^ 2 = f ^ 2 := by
  have : (passing f).1 0 - (passing f).1 1 = !₂[-(3 / 5 * f), -(4 / 5 * f)] := by
    ext j
    fin_cases j <;> simp [passing]
  rw [this, norm_vec2_sq]
  ring

theorem passing_approach {f : ℝ} (hf : 0 < f) :
    ⟪(passing f).1 0 - (passing f).1 1, (passing f).2 0 - (passing f).2 1⟫ < 0 := by
  simp [passing, PiLp.inner_apply, Fin.sum_univ_two]
  linarith

/-- No roundabout can be negotiated for `passing` aircraft: their flight paths never meet, so
no center lies ahead of both (`ConditionC`). -/
theorem passing_not_negotiable (p : ℝ) {f : ℝ} (hf : 0 < f) :
    ∀ res, res ∉ SetM.run (agreeFtrm p (passing f).1 (passing f).2) := by
  rintro ⟨ω, c, r⟩ h
  obtain ⟨-, hC, -, -⟩ := negotiated_of_agree h
  obtain ⟨l, -, hl⟩ := (hC 0).2
  obtain ⟨m, -, hm⟩ := (hC 1).2
  have h0 := congrArg (· 1) hl
  have h1 := congrArg (· 1) hm
  simp [passing] at h0 h1
  linarith

/-- The stuck configuration: free flight with radius `1`, the aircraft `passing` at far
separation, at time `0`. -/
def Stuck (p : ℝ) (y : Config (TurnRates 2) FtrmAdvisory (xd 2)) : Prop :=
  y.command = .free 1 ∧ y.state = passing (far p 1) ∧ y.time = 0

theorem far_pos {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) : 0 < far p r := by
  unfold far
  positivity

/-- Every cycle from the stuck configuration ends where it starts. -/
theorem stuck_step (p : ℝ) (hp : 0 < p) (y : Config (TurnRates 2) FtrmAdvisory (xd 2))
    (hy : Stuck p y) : ∀ z ∈ SetM.run ((ftrm p).step y), Stuck p z := by
  obtain ⟨k, a, s, t⟩ := y
  obtain ⟨rfl, rfl, rfl⟩ := hy
  intro z hz
  rw [HybridModel.mem_step_iff_of_no_interrupt _ rfl] at hz
  obtain ⟨k', -, c, hc, s', d', hf, rfl⟩ := hz
  have hc' : c = .free 1 := by
    rcases (mem_run_orElse _ _ _).mp hc with hc | hc
    · exact (mem_run_pure _ _).mp hc
    · simp only [nextPhase, negotiate, mem_run_bind] at hc
      obtain ⟨res, hres, -⟩ := hc
      exact (passing_not_negotiable p (far_pos hp zero_le_one) res hres).elim
  subst hc'
  obtain ⟨rfl, rfl⟩ := free_flow_stuck (passing_dist _)
    (passing_approach (far_pos hp zero_le_one)) k' hf
  exact ⟨rfl, rfl, by simp⟩

/-- From the stuck configuration, no run gets past time `0`. -/
theorem stuck_time (p : ℝ) (hp : 0 < p) (y : Config (TurnRates 2) FtrmAdvisory (xd 2))
    (hy : Stuck p y) : ∀ z ∈ SetM.run ((ftrm p).program y), z.time = 0 :=
  fun z hz => ((ftrm p).program_invariant (Stuck p) (stuck_step p hp) y hy z hz).2.2

/-- The stuck configuration meets the paper's precondition. -/
def stuckStart (p : ℝ) : Config (TurnRates 2) FtrmAdvisory (xd 2) :=
  ⟨fun _ => 0, .free 1, passing (far p 1), 0⟩

theorem stuckStart_farStart (p : ℝ) : FtrmFarStart p (stuckStart p) := by
  refine ⟨one_pos, ?_, separatedMany_two (le_of_eq (passing_dist _).symm)⟩
  intro i j
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  fin_cases i <;> fin_cases j <;> simp [norm_vec2_sq]

/-- No run from the stuck configuration continues: keeping free flight, it never gets past
time `0`. -/
theorem stuckStart_not_timeLockFree (p : ℝ) (hp : 0 < p) :
    ¬ (ftrm p).TimeLockFree (stuckStart p) := by
  intro hC
  obtain ⟨hT, -⟩ := hC (fun _ => 0) mem_choose (.free 1)
    (mem_orElse_left ((mem_run_pure _ _).mpr rfl))
  obtain ⟨z, hz, htime⟩ := hT 1
  simp only [mem_run_bind] at hz
  obtain ⟨⟨s', d'⟩, hf, hz⟩ := hz
  obtain ⟨rfl, rfl⟩ := free_flow_stuck (passing_dist _)
    (passing_approach (far_pos hp zero_le_one)) _ hf
  have := stuck_time p hp _ ⟨rfl, rfl, by simp [stuckStart]⟩ z hz
  simp only [stuckStart] at htime
  linarith

theorem ftrm_stuck (p : ℝ) (hp : 0 < p) :
    ∃ x, FtrmFarStart p x ∧ ∃ y ∈ SetM.run ((ftrm p).program x), ¬ (ftrm p).TimeLockFree y :=
  ⟨stuckStart p, stuckStart_farStart p, stuckStart p, (ftrm p).mem_program_self _,
    stuckStart_not_timeLockFree p hp⟩

theorem ftrm_not_verified (p : ℝ) (hp : 0 < p)
    (post : Config (TurnRates 2) FtrmAdvisory (xd 2) → Prop) :
    ¬ (ftrm p).Verified (FtrmFarStart p) post := by
  intro hV
  obtain ⟨x, hx, y, hy, hstuck⟩ := ftrm_stuck p hp
  exact hstuck (hV.timeLockFree x hx y hy)

end FM09.Structured
