import CPSLib.Examples.FM09.Extra.Model
import CPSLib.Examples.FM09.Direct.Proof

noncomputable section

open CPSLib
open Std.WP
open scoped RealInnerProductSpace
set_option experimental.vcgen true
set_option experimental.intrinsic true

namespace FM09

open TwoAircraft

theorem AC1_circ :
    ∀ (p ω : ℝ) (c : Vec2) (domain : Vec2 × Vec2 × Vec2 × Vec2 → Prop) (x d y e : Vec2),
      R ω c x d y e ∧ Separated p x y →
        ∀ x' d' y' e',
          (x', d', y', e') ∈ SetM.run (evolve (flight ω ω) domain (x, d, y, e)) →
            R ω c x' d' y' e' ∧ Separated p x' y' := pairwise_AC1_circ

theorem AC2 :
    ∀ (ω ρ : ℝ) (domain : Vec2 × Vec2 × Vec2 × Vec2 → Prop) (x d y e : Vec2),
      ∀ x' d' y' e',
        (x', d', y', e') ∈ SetM.run (evolve (flight ω ρ) domain (x, d, y, e)) →
          ‖d'‖ = ‖d‖ ∧ ‖e'‖ = ‖e‖ := pairwise_AC2

theorem AC3 :
    ∀ (r ω : ℝ) (c x d y e : Vec2),
      0 < r ∧ C r x d y e c ∧ (r * ω) ^ 2 = ‖d‖ ^ 2 ∧ ‖e‖ = ‖d‖ →
        ∀ x' d' y' e',
          (x', d', y', e') ∈ SetM.run (evolve (flight (-ω) (-ω)) (fun _ => True) (x, d, y, e)) →
            ‖x' - c‖ ^ 2 = r ^ 2 → R ω c x' d' y' e' := pairwise_AC3

theorem AC4 :
    ∀ (r ω : ℝ) (c x d y e : Vec2),
      0 < r ∧ 0 < ‖d‖ ∧ C r x d y e c ∧ (r * ω) ^ 2 = ‖d‖ ^ 2 ∧ ‖e‖ = ‖d‖ →
        ∃ (duration : ℝ) (trajectory : ℝ → Vec2 × Vec2 × Vec2 × Vec2),
          0 ≤ duration ∧ duration ≤ Real.pi * r / (3 * ‖d‖) ∧
          IsEvolution trajectory (Evolvable.denotation (flight (-ω) (-ω)))
            (fun _ => True) (x, d, y, e) duration ∧
          let xr := (trajectory duration).1
          let yr := (trajectory duration).2.2.1
          ‖xr - c‖ ^ 2 = r ^ 2 ∧ ‖yr - c‖ ^ 2 = r ^ 2 := pairwise_AC4

theorem AC5 :
    ∀ (p b T : ℝ) (x d y e : Vec2) (ω ρ : ℝ → ℝ),
      0 ≤ p ∧ 0 ≤ b ∧ 0 ≤ T ∧ ‖d‖ ^ 2 ≤ ‖e‖ ^ 2 ∧ ‖e‖ ^ 2 ≤ b ^ 2 ∧
      Separated (Real.sqrt 2 * (p + 2 * b * T)) x y →
        ∀ (duration : ℝ) (trajectory : ℝ → Vec2 × Vec2 × Vec2 × Vec2),
          0 ≤ duration → duration ≤ T →
          IsEvolution trajectory
            (Evolvable.denotation
              (fun (t : ℝ) (st : Vec2 × Vec2 × Vec2 × Vec2) => flight (ω t) (ρ t) st))
            (fun _ => True) (x, d, y, e) duration →
          let x' := (trajectory duration).1
          let y' := (trajectory duration).2.2.1
          Separated p x' y' := pairwise_AC5

theorem AC7 :
    ∀ (p ω : ℝ) (c x d y e : Vec2),
      R ω c x d y e ∧ Separated p x y →
        ∀ x' d' y' e',
          (x', d', y', e') ∈ SetM.run (evolve (flight 0 0) (fun _ => True) (x, d, y, e)) →
            Separated p x' y' := pairwise_AC7

/-! ## Two-aircraft instances of the fleet safety results -/

theorem separatedMany_pair (p : ℝ) (x y : Vec2) :
    SeparatedMany p ![x, y] ↔ Separated p x y := by
  constructor
  · intro h
    exact h 0 1 (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Separated, norm_sub_rev]

theorem equalSpeedsMany_pair (d e : Vec2) :
    EqualSpeeds ![d, e] ↔ ‖d‖ = ‖e‖ := by
  constructor
  · intro h
    exact h 0 1
  · intro h i j
    fin_cases i <;> fin_cases j <;> simp_all

theorem ntrm_many_two_safe (p : ℝ) (x d y e : Vec2)
    (h : Separated p x y) :
    ∀ res ∈ SetM.run (Direct.ntrmProg p ![x, y] ![d, e]), Separated p (res 0) (res 1) := by
  intro res hrun
  exact Direct.ntrm_safe 2 p ![x, y] ![d, e] ((separatedMany_pair p x y).2 h)
    res hrun 0 1 (by decide)

theorem ftrm_many_two_end_safe (p r : ℝ) (x d y e : Vec2)
    (h : 0 ≤ p ∧ ‖d‖ = ‖e‖ ∧ 0 < r ∧ Separated (far p r) x y) :
    ∀ res ∈ SetM.run (Direct.ftrmProg p r ![x, y] ![d, e]), Separated p (res.x 0) (res.x 1) := by
  intro res hrun
  exact Direct.ftrm_end_safe p r ![x, y] ![d, e]
    ⟨h.1, (equalSpeedsMany_pair d e).2 h.2.1, h.2.2.1,
      (separatedMany_pair (far p r) x y).2 h.2.2.2⟩ res hrun 0 1 (by decide)

theorem ftrm_many_two_throughout_safe (p r : ℝ) (x d y e : Vec2)
    (h : 0 ≤ p ∧ ‖d‖ = ‖e‖ ∧ 0 < r ∧ Separated (far p r) x y) :
    ∀ st ∈ SetM.run (Direct.ftrmProg p r ![x, y] ![d, e]), ∀ k : Fin 5,
      ∀ res ∈ SetM.run (Direct.ftrmPrefixProg p st.r k st.x st.d),
        Separated p (res 0) (res 1) := by
  intro st hrun k res hprefix
  exact Direct.ftrm_throughout_safe p r ![x, y] ![d, e]
    ⟨h.1, (equalSpeedsMany_pair d e).2 h.2.1, h.2.2.1,
      (separatedMany_pair (far p r) x y).2 h.2.2.2⟩ st hrun k res hprefix 0 1 (by decide)

/-! ## Original two-aircraft controllers -/

def freeStep (p ω ρ : ℝ) (x d y e : Vec2) :=
  evolve (flight ω ρ) (fun (x, _, y, _) => Separated p x y) (x, d, y, e)

@[spec] theorem freeStep_spec (p ω ρ : ℝ) (x d y e : Vec2) :
    ⦃Separated p x y⦄ freeStep p ω ρ x d y e
    ⦃fun (xr, dr, yr, er) => Separated p xr yr ∧ ‖dr‖ = ‖d‖ ∧ ‖er‖ = ‖e‖⦄ := by
  constructor
  intro hpre
  apply SetM.wp_and
  · exact dW (ode := flight ω ρ)
      (pre := fun (x, (_ : Vec2), y, (_ : Vec2)) => Separated p x y)
      (fun _ hdom => hdom) (x, d, y, e) hpre
  · intro ⟨xr, dr, yr, er⟩ hrun
    exact AC2 ω ρ _ x d y e xr dr yr er hrun

def free' (p : ℝ) (x d₀ y e₀ : Vec2) : SetM (Vec2 × Vec2 × Vec2 × Vec2)
    requires Separated p x y
    ensures (xr, dr, yr, er) => Separated p xr yr ∧ ‖dr‖ = ‖d₀‖ ∧ ‖er‖ = ‖e₀‖
    := do
  let mut (x, d, y, e) := (x, d₀, y, e₀)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => Separated p x y ∧ ‖d‖ = ‖d₀‖ ∧ ‖e‖ = ‖e₀‖ do
    let ω ← choose ℝ
    let ρ ← choose ℝ
    (x, d, y, e) ← freeStep p ω ρ x d y e
  return (x, d, y, e)

theorem AC1_free :
    ∀ (p r : ℝ) (x d y e : Vec2), Separated (far p r) x y →
      ∀ x' d' y' e', (x', d', y', e') ∈ SetM.run (free_f p r x d y e) →
        Separated (far p r) x' y' ∧ ‖d'‖ = ‖d‖ ∧ ‖e'‖ = ‖e‖ := by
  intro p r x d y e hpre x' d' y' e' hrun
  exact (free'.spec (far p r) x d y e).le_wp hpre (x', d', y', e') hrun

def agree_f' (p : ℝ) (x d y e : Vec2) : SetM (ℝ × Vec2 × ℝ)
    requires True
    ensures (ω, c, r) => 0 ≤ r ∧ C r x d y e c ∧ Separated (far p r) x y ∧
      (r * ω) ^ 2 = ‖d‖ ^ 2
    := do
  let c ← choose Vec2
  let r ← chooseFrom {r : ℝ | r > 0}
  ensure (C r x d y e c)
  unless Separated (far p r) x y do abort
  let ω ← choose ℝ
  unless (r * ω) ^ 2 = ‖d‖ ^ 2 do abort
  return (ω, c, r)
where finally
  | spec => all_goals grind [SetM.run]

theorem AC6 :
    ∀ (p : ℝ) (x d y e : Vec2),
      ∀ ω c r, (ω, c, r) ∈ SetM.run (agree_f p x d y e) →
        0 ≤ r ∧ C r x d y e c ∧ Separated (far p r) x y ∧
          (r * ω) ^ 2 = ‖d‖ ^ 2 := by
  intro p x d y e ω c r hrun
  exact (agree_f'.spec p x d y e).le_wp trivial (ω, c, r) hrun

theorem AC7_live :
    ∀ (ω : ℝ) (c x d y e : Vec2),
      R ω c x d y e ∧ d ≠ e →
        ∀ a : ℝ, ∃ x' d' y' e', (x', d', y', e') ∈ SetM.run (exitEvol (x, d, y, e)) ∧
          a ^ 2 < ‖x' - y'‖ ^ 2 := by
  intro ω c x d y e hpre a
  have hv : 0 < ‖d - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpre.2)
  let T := (|a| + ‖x - y‖ + 1) / ‖d - e‖
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have htime : T * ‖d - e‖ = |a| + ‖x - y‖ + 1 := by
    dsimp [T]
    exact div_mul_cancel₀ _ hv.ne'
  have hdiff : (x + T • d) - (y + T • e) = x - y + T • (d - e) := by
    simp only [smul_sub]
    abel
  have htriangle := norm_sub_le (x - y + T • (d - e)) (x - y)
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT,
    htime] at htriangle
  refine ⟨x + T • d, d, y + T • e, e, ?_, ?_⟩
  · exact SemanticODE.mem_evolveSemantic _ _ _ T _ hT
      (straightTrajectory_evolution x d y e T)
  · rw [hdiff]
    nlinarith [sq_abs a, norm_nonneg (x - y + T • (d - e)), abs_nonneg a]

theorem AC4_live :
    ∀ (r ω : ℝ) (c x d y e : Vec2),
      0 < r ∧ 0 < ‖d‖ ∧ C r x d y e c ∧ (r * ω) ^ 2 = ‖d‖ ^ 2 ∧ ‖e‖ = ‖d‖ →
        ∃ x' d' y' e', (x', d', y', e') ∈ SetM.run (entry_f ω r c x d y e) ∧
          ‖x' - c‖ ^ 2 = r ^ 2 ∧ ‖y' - c‖ ^ 2 = r ^ 2 := by
  intro r ω c x d y e hpre
  obtain ⟨T, path, hT, _, hevo, hradii⟩ := AC4 r ω c x d y e hpre
  have hrun : path T ∈ SetM.run (entryEvol ω (x, d, y, e)) :=
    SemanticODE.mem_evolveSemantic _ _ _ T path hT hevo
  rcases hfinal : path T with ⟨xr, dr, yr, er⟩
  simp only [hfinal] at hradii hrun
  refine ⟨xr, dr, yr, er, ?_, hradii⟩
  unfold entry_f
  apply mem_run_bind_of hrun
  simp only [hradii.1, ite_true]
  rfl

theorem AC6_feasible :
    ∀ (p l : ℝ) (x d y e : Vec2),
      0 < l ∧ x + l • d = y + l • e ∧ ‖d‖ = ‖e‖ ∧ 0 < ‖d‖ ∧
      Separated (far p (l * ‖d‖ / Real.sqrt 3)) x y →
        ∃ ω : ℝ, (ω, x + l • d, l * ‖d‖ / Real.sqrt 3) ∈ SetM.run (agree_f p x d y e) := by
  intro p l x d y e ⟨hl, hinter, hde, hd, hsep⟩
  let c := x + l • d
  let r := l * ‖d‖ / Real.sqrt 3
  let ω := Real.sqrt 3 / l
  have hroot : 0 < Real.sqrt 3 := by positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrad : Real.sqrt 3 * r = l * ‖d‖ := by dsimp [r]; field_simp
  have hx : ‖x - c‖ = l * ‖d‖ := by
    have hvec : x - c = -(l • d) := by dsimp [c]; abel
    rw [hvec, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  have hy : ‖y - c‖ = l * ‖d‖ := by
    have hvec : y - c = -(l • e) := by dsimp [c]; rw [hinter]; abel
    rw [hvec, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hl, ← hde]
  have hentry : C r x d y e c :=
    ⟨by rw [hx, hrad], l, hl.le, rfl,
      by rw [hy, hrad], l, hl.le, hinter.symm⟩
  have hspeed : (r * ω) ^ 2 = ‖d‖ ^ 2 := by
    have hmul : r * ω = ‖d‖ := by dsimp [r, ω]; field_simp
    rw [hmul]
  apply Exists.intro ω
  unfold agree_f
  apply mem_run_bind_of (x := c)
  · trivial
  apply mem_run_bind_of (x := r)
  · exact hr
  apply mem_run_bind_of (x := ())
  · exact hentry
  simp only [show Separated (far p r) x y from hsep, ite_true]
  apply mem_run_bind_of (x := ω)
  · trivial
  simp only [hspeed, ite_true]
  rfl

def freeSafeStep (p r ω ρ : ℝ) (x d y e : Vec2) := freeStep (far p r) ω ρ x d y e

@[spec] theorem freeSafeStep_spec (p r ω ρ : ℝ) (x d y e : Vec2) :
    ⦃0 ≤ p ∧ 0 ≤ r ∧ Separated p x y⦄ freeSafeStep p r ω ρ x d y e
    ⦃fun (xr, dr, yr, er) => Separated p xr yr ∧ ‖dr‖ = ‖d‖ ∧ ‖er‖ = ‖e‖⦄ := by
  constructor
  rintro ⟨hp, hr, _⟩
  apply SetM.wp_and
  · exact dW (ode := flight ω ρ) (pre := fun _ => True)
      (fun (xr, _, yr, _) hdom => separated_of_far p r xr yr hp hr hdom)
      (x, d, y, e) trivial
  · intro ⟨xr, dr, yr, er⟩ hrun
    exact AC2 ω ρ _ x d y e xr dr yr er hrun

/-- Free flight preserves ordinary separation even when no positive-duration
flight is possible. Its zero-iteration branch simply retains the safe state. -/
def free_safe (p r : ℝ) (x d₀ y e₀ : Vec2) : SetM (Vec2 × Vec2 × Vec2 × Vec2)
    requires 0 ≤ p ∧ 0 ≤ r ∧ Separated p x y
    ensures (xr, dr, yr, er) => Separated p xr yr ∧ ‖dr‖ = ‖d₀‖ ∧ ‖er‖ = ‖e₀‖
    := do
  let mut (x, d, y, e) := (x, d₀, y, e₀)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff =>
        0 ≤ p ∧ 0 ≤ r ∧ Separated p x y ∧ ‖d‖ = ‖d₀‖ ∧ ‖e‖ = ‖e₀‖ do
    let ω ← choose ℝ
    let ρ ← choose ℝ
    (x, d, y, e) ← freeSafeStep p r ω ρ x d y e
  return (x, d, y, e)

def safeCirc (_p ω : ℝ) (_c x₀ d₀ y₀ e₀ x d y e : Vec2) :=
  circEvol ω x₀ d₀ y₀ e₀ (x, d, y, e)

@[spec] theorem safeCirc_spec (p ω : ℝ) (c x₀ d₀ y₀ e₀ x d y e : Vec2) :
    ⦃R ω c x d y e ∧ Separated p x y⦄
    safeCirc p ω c x₀ d₀ y₀ e₀ x d y e
    ⦃fun (xr, dr, yr, er) => R ω c xr dr yr er ∧ Separated p xr yr ∧
      ‖dr‖ = ‖d‖ ∧ ‖er‖ = ‖e‖⦄ := by
  constructor
  intro hpre ⟨xr, dr, yr, er⟩ hrun
  obtain ⟨hR, hsep⟩ := AC1_circ p ω c _ x d y e hpre xr dr yr er hrun
  exact ⟨hR, hsep, AC2 ω ω _ x d y e xr dr yr er hrun⟩

def safeExit (_p _ω : ℝ) (_c x d y e : Vec2) := exitEvol (x, d, y, e)

@[spec] theorem safeExit_spec (p ω : ℝ) (c x d y e : Vec2) :
    ⦃R ω c x d y e ∧ Separated p x y⦄ safeExit p ω c x d y e
    ⦃fun (xr, dr, yr, er) => Separated p xr yr ∧ ‖dr‖ = ‖d‖ ∧ ‖er‖ = ‖e‖⦄ := by
  constructor
  intro hpre ⟨xr, dr, yr, er⟩ hrun
  exact ⟨AC7 p ω c x d y e hpre xr dr yr er hrun,
    AC2 0 0 (fun _ => True) x d y e xr dr yr er hrun⟩

def circ_f' (p ω : ℝ) (c x₀ d₀ y₀ e₀ x d y e : Vec2) : SetM (Vec2 × Vec2 × Vec2 × Vec2)
    requires R ω c x d y e ∧ Separated p x y
    ensures (xr, dr, yr, er) => R ω c xr dr yr er ∧ Separated p xr yr ∧
      ‖dr‖ = ‖d‖ ∧ ‖er‖ = ‖e‖
    := do
  let (x, d, y, e) ← safeCirc p ω c x₀ d₀ y₀ e₀ x d y e
  ensure (ExitReadyPair x₀ d₀ y₀ e₀ (x, d, y, e))
  return (x, d, y, e)

def exit_f' (p ω : ℝ) (c x d y e : Vec2) : SetM (Vec2 × Vec2 × Vec2 × Vec2)
    requires R ω c x d y e ∧ Separated p x y
    ensures (xr, dr, yr, er) => Separated p xr yr ∧ ‖dr‖ = ‖d‖ ∧ ‖er‖ = ‖e‖
    := do
  let (x, d, y, e) ← safeExit p ω c x d y e
  return (x, d, y, e)

theorem AC5_entry :
    ∀ (p r ω : ℝ) (c x d y e : Vec2),
      0 ≤ p ∧ 0 ≤ r ∧ C r x d y e c ∧ (r * ω) ^ 2 = ‖d‖ ^ 2 ∧ ‖e‖ = ‖d‖ ∧
      Separated (far p r) x y →
        ∀ x' d' y' e', (x', d', y', e') ∈ SetM.run (entryEvol ω (x, d, y, e)) →
          Separated p x' y' := by
  intro p r ω c x d y e ⟨hp, hr, hentry, hspeed, hde, hsep⟩ x' d' y' e' hrun
  exact unrestricted_entry_safe p r ω c x d y e hp hr hentry hspeed hde hsep
    (fun _ => True) (x', d', y', e') hrun

def unrestrictedEntryStep (_p _r ω : ℝ) (_c x d y e : Vec2) :=
  entryEvol ω (x, d, y, e)

@[spec] theorem unrestrictedEntryStep_spec (p r ω : ℝ) (c x d y e : Vec2) :
    ⦃0 ≤ p ∧ 0 ≤ r ∧ C r x d y e c ∧ (r * ω) ^ 2 = ‖d‖ ^ 2 ∧
      ‖e‖ = ‖d‖ ∧ Separated (far p r) x y⦄
    unrestrictedEntryStep p r ω c x d y e
    ⦃fun (xr, dr, yr, er) => Separated p xr yr ∧
      (‖xr - c‖ ^ 2 = r ^ 2 → R ω c xr dr yr er) ∧
      ‖dr‖ = ‖d‖ ∧ ‖er‖ = ‖e‖⦄ := by
  constructor
  rintro ⟨hp, hr, hentry, hspeed, hde, hsep⟩ ⟨xr, dr, yr, er⟩ hrun
  exact ⟨AC5_entry p r ω c x d y e ⟨hp, hr, hentry, hspeed, hde, hsep⟩ xr dr yr er hrun,
    unrestricted_entry_tangent r ω c x d y e hr hentry hspeed hde (xr, dr, yr, er) hrun,
    AC2 (-ω) (-ω) (fun _ => True) x d y e xr dr yr er hrun⟩

/-- A contract for the unchanged `entry_f`, including every permitted extra turn. -/
def unrestrictedEntry (p r ω : ℝ) (c x d y e : Vec2) : SetM (Vec2 × Vec2 × Vec2 × Vec2)
    requires 0 ≤ p ∧ 0 ≤ r ∧ C r x d y e c ∧ (r * ω) ^ 2 = ‖d‖ ^ 2 ∧
      ‖e‖ = ‖d‖ ∧ Separated (far p r) x y
    ensures (xr, dr, yr, er) => R ω c xr dr yr er ∧ Separated p xr yr ∧
      ‖dr‖ = ‖d‖ ∧ ‖er‖ = ‖e‖
    := do
  let (x, d, y, e) ← unrestrictedEntryStep p r ω c x d y e
  unless ‖x - c‖ ^ 2 = r ^ 2 do abort
  return (x, d, y, e)

theorem entry_f_safe (p r ω : ℝ) (c x d y e : Vec2)
    (hpre : 0 ≤ p ∧ 0 ≤ r ∧ C r x d y e c ∧ (r * ω) ^ 2 = ‖d‖ ^ 2 ∧
      ‖e‖ = ‖d‖ ∧ Separated (far p r) x y) :
    ∀ res ∈ SetM.run (entry_f ω r c x d y e),
      let (xr, dr, yr, er) := res
      R ω c xr dr yr er ∧ Separated p xr yr ∧ ‖dr‖ = ‖d‖ ∧ ‖er‖ = ‖e‖ := by
  intro res hrun
  exact (unrestrictedEntry.spec p r ω c x d y e).le_wp hpre res hrun



/-- The unrestricted circular phase of the NTRM controller. -/
def circStep (_p ω : ℝ) (_c x d y e : Vec2) :=
  evolve (flight ω ω) (fun _ => True) (x, d, y, e)

@[spec] theorem circStep_spec (p ω : ℝ) (c x d y e : Vec2) :
    ⦃R ω c x d y e ∧ Separated p x y⦄ circStep p ω c x d y e
    ⦃fun (xr, _, yr, _) => Separated p xr yr⦄ := by
  constructor
  intro hpre ⟨xr, dr, yr, er⟩ hrun
  exact (AC1_circ p ω c _ x d y e hpre xr dr yr er hrun).2

/-- Figure 5: compose the AC1 phase contracts with instantaneous entry. -/
def ntrm' (p : ℝ) (x d y e : Vec2) : SetM Result
    requires Separated p x y
    ensures res => Separated p res.x res.y
    := do
  let mut (x, d, y, e) := (x, d, y, e)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => Separated p x y do
    (x, d, y, e) ← free' p x d y e
    let (ω, c) ← Direct.agree
    (d, e) := entry_n ω c x y
    (x, d, y, e) ← circStep p ω c x d y e
  return { x, y }
where finally
  | spec => all_goals simp_all [entry_n]

theorem ntrm_pair_safe :
    ∀ (p : ℝ) (x d y e : Vec2), Separated p x y →
      ∀ res ∈ SetM.run (ntrm p x d y e),
        Separated p res.x res.y := by
  intro p x d y e hpre res hrun
  exact (ntrm'.spec p x d y e).le_wp hpre res hrun

/-- The full-state FTRM preserves separation and equal speeds, carrying the
latest negotiated radius into the next iteration and the returned state. -/
def ftrm' (p r : ℝ) (x₀ d₀ y₀ e₀ : Vec2) : SetM FtrmPairResult
    requires 0 ≤ p ∧ 0 ≤ r ∧ ‖d₀‖ = ‖e₀‖ ∧ Separated p x₀ y₀
    ensures res => 0 ≤ res.r ∧ ‖res.d‖ = ‖res.e‖ ∧ Separated p res.x res.y
    := do
  let mut (x, d, y, e) := (x₀, d₀, y₀, e₀)
  let mut r := r
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => 0 ≤ p ∧ 0 ≤ r ∧ ‖d‖ = ‖e‖ ∧ Separated p x y do
    (x, d, y, e) ← free_safe p r x d y e
    let (ω, c, r_new) ← agree_f' p x d y e
    r := r_new
    let (x₀, d₀, y₀, e₀) := (x, d, y, e)
    (x, d, y, e) ← unrestrictedEntry p r ω c x d y e
    (x, d, y, e) ← circ_f' p ω c x₀ d₀ y₀ e₀ x d y e
    (x, d, y, e) ← exit_f' p ω c x d y e
  return { x, d, y, e, r }

@[spec] theorem ftrm_spec (p r : ℝ) (x d y e : Vec2) :
    ⦃0 ≤ p ∧ 0 ≤ r ∧ ‖d‖ = ‖e‖ ∧ Separated p x y⦄ ftrm p r x d y e
    ⦃fun res => 0 ≤ res.r ∧ ‖res.d‖ = ‖res.e‖ ∧ Separated p res.x res.y⦄ := by
  exact ftrm'.spec p r x d y e

def ftrmPrefix' (p r : ℝ) (k : Fin 5) (x d y e : Vec2) : SetM Result
    requires 0 ≤ p ∧ 0 ≤ r ∧ ‖d‖ = ‖e‖ ∧ Separated p x y
    ensures res => Separated p res.x res.y
    := do
  let (x, d, y, e) ← free_safe p r x d y e
  if k = 0 then return { x, y }
  let (ω, c, r) ← agree_f' p x d y e
  if k = 1 then return { x, y }
  let (x₀, d₀, y₀, e₀) := (x, d, y, e)
  let (x, d, y, e) ← unrestrictedEntryStep p r ω c x d y e
  if k = 2 then return { x, y }
  unless ‖x - c‖ ^ 2 = r ^ 2 do abort
  let (x, d, y, e) ← safeCirc p ω c x₀ d₀ y₀ e₀ x d y e
  if k = 3 then return { x, y }
  ensure (ExitReadyPair x₀ d₀ y₀ e₀ (x, d, y, e))
  let (x, _, y, _) ← safeExit p ω c x d y e
  return { x, y }

@[spec] theorem ftrmPrefix_spec (p r : ℝ) (k : Fin 5) (x d y e : Vec2) :
    ⦃0 ≤ p ∧ 0 ≤ r ∧ ‖d‖ = ‖e‖ ∧ Separated p x y⦄ ftrmPrefix p r k x d y e
    ⦃fun res => Separated p res.x res.y⦄ := by
  exact ftrmPrefix'.spec p r k x d y e

theorem ftrm_pair_end_safe :
    ∀ (p r : ℝ) (x d y e : Vec2),
      0 ≤ p ∧ ‖d‖ = ‖e‖ ∧ 0 < r ∧ Separated (far p r) x y →
        ∀ res ∈ SetM.run (ftrm p r x d y e),
          Separated p res.x res.y := by
  rintro p r x d y e ⟨hp, hde, hr, hsep⟩ res hrun
  have hpost := (ftrm_spec p r x d y e).le_wp
    ⟨hp, hr.le, hde, separated_of_far p r x y hp hr.le hsep⟩ res hrun
  exact hpost.2.2

theorem ftrm_pair_throughout_safe :
    ∀ (p r : ℝ) (x d y e : Vec2),
      0 ≤ p ∧ ‖d‖ = ‖e‖ ∧ 0 < r ∧ Separated (far p r) x y →
        ∀ st ∈ SetM.run (ftrm p r x d y e),
          ∀ k : Fin 5, ∀ res ∈ SetM.run (ftrmPrefix p st.r k st.x st.d st.y st.e),
            Separated p res.x res.y := by
  rintro p r x d y e ⟨hp, hde, hr, hsep⟩ st hrun k res hprefix
  obtain ⟨hri, hdi, hsafe⟩ := (ftrm_spec p r x d y e).le_wp
    ⟨hp, hr.le, hde, separated_of_far p r x y hp hr.le hsep⟩ st hrun
  exact (ftrmPrefix_spec p st.r k st.x st.d st.y st.e).le_wp ⟨hp, hri, hdi, hsafe⟩ res hprefix

/-! ## Theorem 1: arbitrary modified entry procedures -/

/-- AC2 for a clocked entry with independent, time-varying turn rates. -/
theorem entryDynamics_speeds (turnX turnY : ℝ → ℝ) (T : ℝ) (x d y e : Vec2) :
    wp (evolve (entryDynamics turnX turnY) (entryDomain T)
      ((x, d, y, e), (0 : ℝ)))
      (fun res => ‖res.1.2.1‖ = ‖d‖ ∧ ‖res.1.2.2.2‖ = ‖e‖) estack⟨⟩ := by
  apply (evolveSemantic_spec (Evolvable.denotation (entryDynamics turnX turnY))
    (entryDomain T) ((x, d, y, e), (0 : ℝ))
    (Q := fun res => ‖res.1.2.1‖ = ‖d‖ ∧ ‖res.1.2.2.2‖ = ‖e‖)).le_wp
  intro duration htime path hevo
  have hc := fun t ht => flight_components (turnX t) (turnY t) (hevo.2.2.1 t ht)
  simpa only [hevo.1, velocityD, velocityE] using
    And.intro
      (speed_constant_variable turnX (fun t => velocityD (path t).1) duration htime
        (fun t ht => (hc t ht).2.1))
      (speed_constant_variable turnY (fun t => velocityE (path t).1) duration htime
        (fun t ht => (hc t ht).2.2.2))

theorem modifiedEntryEvol_speeds (entry : EntryProcedure) (bound : EntryTimeBound)
    (r ω : ℝ) (c x d y e : Vec2) :
    wp (modifiedEntryEvol entry bound r ω c x d y e)
      (fun res => ‖res.1.2.1‖ = ‖d‖ ∧ ‖res.1.2.2.2‖ = ‖e‖) estack⟨⟩ := by
  exact WPMonad.bind_le_wp_bind (entry r ω c x d y e)
    (fun (turnX, turnY) =>
      evolve (entryDynamics turnX turnY) (entryDomain (bound r ω c x d y e))
        ((x, d, y, e), (0 : ℝ)))
    (fun res => ‖res.1.2.1‖ = ‖d‖ ∧ ‖res.1.2.2.2‖ = ‖e‖) estack⟨⟩
    (fun (turnX, turnY) _ => entryDynamics_speeds turnX turnY _ x d y e)

def modifiedEntryEvolSafe (entry : EntryProcedure) (bound : EntryTimeBound)
    (_p r ω : ℝ) (c x d y e : Vec2) :=
  modifiedEntryEvol entry bound r ω c x d y e

@[spec] theorem modifiedEntryEvolSafe_spec (entry : EntryProcedure) (bound : EntryTimeBound)
    (p r ω : ℝ) (c x d y e : Vec2) :
    ⦃ModifiedEntryContract entry bound p ∧
      0 ≤ p ∧ 0 ≤ r ∧ C r x d y e c ∧ (r * ω) ^ 2 = ‖d‖ ^ 2 ∧
      ‖e‖ = ‖d‖ ∧ Separated (far p r) x y⦄
    modifiedEntryEvolSafe entry bound p r ω c x d y e
    ⦃fun (st, t) => Separated p st.1 st.2.2.1 ∧
      (t = bound r ω c x d y e → R ω c st.1 st.2.1 st.2.2.1 st.2.2.2) ∧
      ‖st.2.1‖ = ‖d‖ ∧ ‖st.2.2.2‖ = ‖e‖⦄ := by
  exact ⟨fun ⟨hcontract, hpre⟩ res hrun =>
    let hs := (hcontract r ω c x d y e hpre).2 res hrun
    ⟨hs.1, hs.2, modifiedEntryEvol_speeds entry bound r ω c x d y e res hrun⟩⟩

def modifiedEntryCompleteSafe (entry : EntryProcedure) (bound : EntryTimeBound)
    (p r ω : ℝ) (c x d y e : Vec2) : SetM (Vec2 × Vec2 × Vec2 × Vec2)
    requires ModifiedEntryContract entry bound p ∧
      0 ≤ p ∧ 0 ≤ r ∧ C r x d y e c ∧ (r * ω) ^ 2 = ‖d‖ ^ 2 ∧
      ‖e‖ = ‖d‖ ∧ Separated (far p r) x y
    ensures (xr, dr, yr, er) => R ω c xr dr yr er ∧ Separated p xr yr ∧
      ‖dr‖ = ‖d‖ ∧ ‖er‖ = ‖e‖
    := do
  let T := bound r ω c x d y e
  let (st, t) ← modifiedEntryEvolSafe entry bound p r ω c x d y e
  ensure (t = T)
  return st

def modifiedEntryPrefixSafe (entry : EntryProcedure) (bound : EntryTimeBound)
    (p r ω : ℝ) (c x d y e : Vec2) : SetM (Vec2 × Vec2 × Vec2 × Vec2)
    requires ModifiedEntryContract entry bound p ∧
      0 ≤ p ∧ 0 ≤ r ∧ C r x d y e c ∧ (r * ω) ^ 2 = ‖d‖ ^ 2 ∧
      ‖e‖ = ‖d‖ ∧ Separated (far p r) x y
    ensures (xr, _, yr, _) => Separated p xr yr
    := do
  let (st, _t) ← modifiedEntryEvolSafe entry bound p r ω c x d y e
  return st

def ftrmModified' (entry : EntryProcedure) (bound : EntryTimeBound)
    (p r : ℝ) (x₀ d₀ y₀ e₀ : Vec2) : SetM FtrmPairResult
    requires ModifiedEntryContract entry bound p ∧
      0 ≤ p ∧ 0 ≤ r ∧ ‖d₀‖ = ‖e₀‖ ∧ Separated p x₀ y₀
    ensures res => 0 ≤ res.r ∧ ‖res.d‖ = ‖res.e‖ ∧ Separated p res.x res.y
    := do
  let mut (x, d, y, e) := (x₀, d₀, y₀, e₀)
  let mut r := r
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => ModifiedEntryContract entry bound p ∧
        0 ≤ p ∧ 0 ≤ r ∧ ‖d‖ = ‖e‖ ∧ Separated p x y do
    (x, d, y, e) ← free_safe p r x d y e
    let (ω, c, r_new) ← agree_f' p x d y e
    r := r_new
    let (x₀, d₀, y₀, e₀) := (x, d, y, e)
    (x, d, y, e) ← modifiedEntryCompleteSafe entry bound p r ω c x d y e
    (x, d, y, e) ← circ_f' p ω c x₀ d₀ y₀ e₀ x d y e
    (x, d, y, e) ← exit_f' p ω c x d y e
  return { x, d, y, e, r }

theorem ftrmModified_eq (entry : EntryProcedure) (bound : EntryTimeBound)
    (p r : ℝ) (x d y e : Vec2) :
    ftrmModified entry bound p r x d y e = ftrmModified' entry bound p r x d y e := rfl

@[spec] theorem ftrmModified_spec (entry : EntryProcedure) (bound : EntryTimeBound)
    (p r : ℝ) (x d y e : Vec2) :
    ⦃ModifiedEntryContract entry bound p ∧
      0 ≤ p ∧ 0 ≤ r ∧ ‖d‖ = ‖e‖ ∧ Separated p x y⦄
    ftrmModified entry bound p r x d y e
    ⦃fun res => 0 ≤ res.r ∧ ‖res.d‖ = ‖res.e‖ ∧ Separated p res.x res.y⦄ :=
  ftrmModified'.spec entry bound p r x d y e

def ftrmModifiedPrefix' (entry : EntryProcedure) (bound : EntryTimeBound)
    (p r : ℝ) (k : Fin 5) (x d y e : Vec2) : SetM Result
    requires ModifiedEntryContract entry bound p ∧
      0 ≤ p ∧ 0 ≤ r ∧ ‖d‖ = ‖e‖ ∧ Separated p x y
    ensures res => Separated p res.x res.y
    := do
  let (x, d, y, e) ← free_safe p r x d y e
  if k = 0 then return { x, y }
  let (ω, c, r) ← agree_f' p x d y e
  if k = 1 then return { x, y }
  let (x₀, d₀, y₀, e₀) := (x, d, y, e)
  if k = 2 then
    let (x, _, y, _) ← modifiedEntryPrefixSafe entry bound p r ω c x d y e
    return { x, y }
  let (x, d, y, e) ← modifiedEntryCompleteSafe entry bound p r ω c x d y e
  let (x, d, y, e) ← safeCirc p ω c x₀ d₀ y₀ e₀ x d y e
  if k = 3 then return { x, y }
  ensure (ExitReadyPair x₀ d₀ y₀ e₀ (x, d, y, e))
  let (x, _, y, _) ← safeExit p ω c x d y e
  return { x, y }

theorem ftrmModifiedPrefix_eq (entry : EntryProcedure) (bound : EntryTimeBound)
    (p r : ℝ) (k : Fin 5) (x d y e : Vec2) :
    ftrmModifiedPrefix entry bound p r k x d y e =
      ftrmModifiedPrefix' entry bound p r k x d y e := rfl

@[spec] theorem ftrmModifiedPrefix_spec (entry : EntryProcedure) (bound : EntryTimeBound)
    (p r : ℝ) (k : Fin 5) (x d y e : Vec2) :
    ⦃ModifiedEntryContract entry bound p ∧
      0 ≤ p ∧ 0 ≤ r ∧ ‖d‖ = ‖e‖ ∧ Separated p x y⦄
    ftrmModifiedPrefix entry bound p r k x d y e
    ⦃fun res => Separated p res.x res.y⦄ :=
  ftrmModifiedPrefix'.spec entry bound p r k x d y e

/-- Theorem 1 (modified entry): every complete modified FTRM run is safe whenever
the replacement entry satisfies the bounded-time safety and tangency contract. -/
theorem ftrm_modified_end_safe :
    ∀ (entry : EntryProcedure) (bound : EntryTimeBound) (p r : ℝ) (x d y e : Vec2),
      ModifiedEntryContract entry bound p →
      0 ≤ p ∧ ‖d‖ = ‖e‖ ∧ 0 < r ∧ Separated (far p r) x y →
        ∀ res ∈ SetM.run (ftrmModified entry bound p r x d y e),
          Separated p res.x res.y := by
  exact fun entry bound p r x d y e hcontract ⟨hp, hde, hr, hsep⟩ res hrun =>
    ((ftrmModified_spec entry bound p r x d y e).le_wp
      ⟨hcontract, hp, hr.le, hde, separated_of_far p r x y hp hr.le hsep⟩ res hrun).2.2

/-- Theorem 1 (modified entry), throughout: after any number of complete cycles,
every phase prefix remains safe, including every entry time between zero and `T`. -/
theorem ftrm_modified_throughout_safe :
    ∀ (entry : EntryProcedure) (bound : EntryTimeBound) (p r : ℝ) (x d y e : Vec2),
      ModifiedEntryContract entry bound p →
      0 ≤ p ∧ ‖d‖ = ‖e‖ ∧ 0 < r ∧ Separated (far p r) x y →
        ∀ st ∈ SetM.run (ftrmModified entry bound p r x d y e),
          ∀ k : Fin 5,
          ∀ res ∈ SetM.run (ftrmModifiedPrefix entry bound p st.r k st.x st.d st.y st.e),
            Separated p res.x res.y := by
  exact fun entry bound p r x d y e hcontract ⟨hp, hde, hr, hsep⟩
      st hrun k res hprefix =>
    let hs := (ftrmModified_spec entry bound p r x d y e).le_wp
      ⟨hcontract, hp, hr.le, hde, separated_of_far p r x y hp hr.le hsep⟩
      st hrun
    (ftrmModifiedPrefix_spec entry bound p st.r k st.x st.d st.y st.e).le_wp
      ⟨hcontract, hp, hs.1, hs.2.1, hs.2.2⟩ res hprefix

/-!
## The circle of Fig. 10 never ends after an entry

`circ_f` flies `F(ω)` in the domain `¬ExitReady ∨ ∂ExitReady` and then tests `ExitReady`.
After an entry, the rays of the aircraft first meet their original rays when the circle has
turned more than `π / 3`, and from then on the state lies in the interior of the ready set.
The domain excludes these states, so the evolution stops before the test can pass.

The proof follows one aircraft in the frame of its original heading `d`. Its offset `l` along
`d` satisfies `l * |ω| = √3`, the entry ends after a turn of `π / 3`, and the circle then moves
it by the angle `ψ = |ω| * t - π / 3`. The open set `RayCross` lies inside the ready set and
contains the state at every `ψ` in `(0, π / 2)`.
-/

theorem inner_perp_coord (a b : Vec2) : ⟪a, perp b⟫ = a 1 * b 0 - a 0 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, perp]
  ring

/-- An open condition under which the ray from `x` along `d` meets the open ray from `x₀`
along `d₀`. -/
def RayCross (x₀ d₀ x d : Vec2) : Prop :=
  0 < ⟪d, perp d₀⟫ * ⟪x₀ - x, perp d₀⟫ ∧ 0 < ⟪d, perp d₀⟫ * ⟪x₀ - x, perp d⟫

theorem rays_meet_of_rayCross {x₀ d₀ x d : Vec2} (h : RayCross x₀ d₀ x d) :
    ∃ l m : ℝ, 0 ≤ l ∧ 0 < m ∧ x + l • d = x₀ + m • d₀ := by
  obtain ⟨h1, h2⟩ := h
  have hj : ⟪d, perp d₀⟫ ≠ 0 := by
    intro hj
    rw [hj, zero_mul] at h1
    exact lt_irrefl 0 h1
  refine ⟨⟪x₀ - x, perp d₀⟫ / ⟪d, perp d₀⟫, ⟪x₀ - x, perp d⟫ / ⟪d, perp d₀⟫, ?_, ?_, ?_⟩
  · have hsq : 0 < ⟪d, perp d₀⟫ * ⟪d, perp d₀⟫ := mul_self_pos.mpr hj
    have : ⟪x₀ - x, perp d₀⟫ / ⟪d, perp d₀⟫ =
        ⟪d, perp d₀⟫ * ⟪x₀ - x, perp d₀⟫ / (⟪d, perp d₀⟫ * ⟪d, perp d₀⟫) := by
      field_simp
    rw [this]
    exact (div_pos h1 hsq).le
  · have hsq : 0 < ⟪d, perp d₀⟫ * ⟪d, perp d₀⟫ := mul_self_pos.mpr hj
    have : ⟪x₀ - x, perp d⟫ / ⟪d, perp d₀⟫ =
        ⟪d, perp d₀⟫ * ⟪x₀ - x, perp d⟫ / (⟪d, perp d₀⟫ * ⟪d, perp d₀⟫) := by
      field_simp
    rw [this]
    exact div_pos h2 hsq
  · rw [inner_perp_coord] at hj
    have hj' : d₀ 0 * d 1 - d₀ 1 * d 0 ≠ 0 := fun h => hj (by linarith)
    simp only [inner_perp_coord]
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

theorem isOpen_rayCross_pair (x₀ d₀ y₀ e₀ : Vec2) :
    IsOpen {st : Vec2 × Vec2 × Vec2 × Vec2 |
      RayCross x₀ d₀ st.1 st.2.1 ∧ RayCross y₀ e₀ st.2.2.1 st.2.2.2} := by
  simp only [RayCross, inner_perp_coord, Set.ofPred_and]
  apply_rules [IsOpen.inter, isOpen_lt] <;> fun_prop

/-- The circle after an entry that reached the radius, in the frame of the original heading `e`
(Eq. (2) and Fig. 10). -/
theorem circle_frame (c x₀ e : Vec2) (l ω T₁ t : ℝ) (hω : ω ≠ 0)
    (hx₀ : x₀ + l • e = c) (hC₁ : Real.cos (ω * T₁) = 1 / 2)
    (hS₁ : Real.sin (ω * T₁) = l * ω / 2) :
    x₀ + displacement (-ω) T₁ e + displacement ω t (rotate (-ω) T₁ e) =
      c + ((Real.sin (ω * t) - l * ω * Real.cos (ω * t)) / 2 / ω) • e -
        ((Real.cos (ω * t) + l * ω * Real.sin (ω * t)) / 2 / ω) • perp e ∧
    rotate ω t (rotate (-ω) T₁ e) =
      ((Real.cos (ω * t) + l * ω * Real.sin (ω * t)) / 2) • e +
        ((Real.sin (ω * t) - l * ω * Real.cos (ω * t)) / 2) • perp e := by
  have hx : ∀ i, x₀ i = c i - l * e i := by
    intro i
    rw [← hx₀]
    simp
  constructor <;> ext i <;> fin_cases i <;>
    simp [displacement, rotate, perp, neg_mul, Real.cos_neg, Real.sin_neg, hC₁, hS₁, hx] <;>
    field_simp <;> ring

theorem not_ready_of_frame (c x₀ e X D : Vec2) (l ω γ δ : ℝ) (hl : 0 < l) (hω : ω ≠ 0)
    (he : e ≠ 0) (hx₀ : x₀ + l • e = c)
    (hX : X = c + (δ / ω) • e - (γ / ω) • perp e) (hD : D = γ • e + δ • perp e)
    (hready : ∃ l' m : ℝ, 0 ≤ l' ∧ 0 < m ∧ X + l' • D = x₀ + m • e) :
    ¬(0 < γ ∧ l * ω * δ ≤ 0) := by
  rintro ⟨hγ, hδ⟩
  obtain ⟨l', m, hl', -, hmeet⟩ := hready
  have hs : 0 < ‖e‖ ^ 2 := by positivity
  subst hx₀ hX hD
  have hperp := congrArg (fun v => ⟪v, perp e⟫) hmeet
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_perp_self,
    real_inner_self_eq_norm_sq, norm_perp] at hperp
  have hbal : γ = l' * ω * δ := by
    field_simp at hperp
    nlinarith
  nlinarith [mul_nonneg hl' (neg_nonneg.mpr hδ)]

theorem rayCross_of_frame (c x₀ e X D : Vec2) (l ω γ δ : ℝ) (hl : 0 < l) (hω : ω ≠ 0)
    (he : e ≠ 0) (hx₀ : x₀ + l • e = c)
    (hX : X = c + (δ / ω) • e - (γ / ω) • perp e) (hD : D = γ • e + δ • perp e)
    (hγ : 0 < γ) (hδ : 0 < l * ω * δ) : RayCross x₀ e X D := by
  have hturn : 0 < δ / ω := by
    have : δ / ω = l * ω * δ / (l * ω ^ 2) := by field_simp
    rw [this]
    exact div_pos hδ (by positivity)
  have hs : 0 < e 0 ^ 2 + e 1 ^ 2 := by
    have : 0 < ‖e‖ ^ 2 := by positivity
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using this
  subst hx₀ hX hD
  have key1 : ⟪γ • e + δ • perp e, perp e⟫ * ⟪x₀ - (x₀ + l • e + (δ / ω) • e - (γ / ω) • perp e),
      perp e⟫ = (e 0 ^ 2 + e 1 ^ 2) ^ 2 * (γ * (δ / ω)) := by
    simp only [inner_perp_coord]
    simp [perp]
    ring
  have key2 : ⟪γ • e + δ • perp e, perp e⟫ * ⟪x₀ - (x₀ + l • e + (δ / ω) • e - (γ / ω) • perp e),
      perp (γ • e + δ • perp e)⟫ =
        (e 0 ^ 2 + e 1 ^ 2) ^ 2 * (l * δ ^ 2 + δ / ω * (δ ^ 2 + γ ^ 2)) := by
    simp only [inner_perp_coord]
    simp [perp]
    ring
  refine ⟨?_, ?_⟩
  · rw [key1]
    positivity
  · rw [key2]
    have : 0 < δ ^ 2 + γ ^ 2 := by positivity
    positivity

theorem turn_sin (l ω t : ℝ) (hl : l * |ω| = √3) :
    l * ω * Real.sin (ω * t) = √3 * Real.sin (|ω| * t) := by
  rcases le_or_gt 0 ω with h | h
  · rw [abs_of_nonneg h] at hl ⊢
    rw [hl]
  · rw [abs_of_neg h] at hl ⊢
    have : l * ω = -√3 := by linarith
    rw [this, neg_mul ω t, Real.sin_neg]
    ring

theorem frame_angles (l ω t : ℝ) (hl : l * |ω| = √3) :
    (Real.cos (ω * t) + l * ω * Real.sin (ω * t)) / 2 = Real.cos (|ω| * t - Real.pi / 3) ∧
    l * ω * ((Real.sin (ω * t) - l * ω * Real.cos (ω * t)) / 2) =
      √3 * Real.sin (|ω| * t - Real.pi / 3) := by
  have hs := turn_sin l ω t hl
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq : (l * ω) ^ 2 = 3 := by rw [mul_pow, ← sq_abs ω, ← mul_pow, hl, h3]
  rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
    ← cos_abs_mul ω t]
  constructor
  · rw [hs]
    ring
  · have : l * ω * ((Real.sin (ω * t) - l * ω * Real.cos (ω * t)) / 2) =
        (l * ω * Real.sin (ω * t) - (l * ω) ^ 2 * Real.cos (ω * t)) / 2 := by ring
    rw [this, hs, hq, cos_abs_mul ω t]
    linear_combination (Real.cos (|ω| * t) / 2) * h3

theorem circ_f_never_ends :
    ∀ (r ω : ℝ) (c x d y e : Vec2),
      0 < r ∧ C r x d y e c ∧ (r * ω) ^ 2 = ‖d‖ ^ 2 ∧ ‖e‖ = ‖d‖ →
        ∀ x₁ d₁ y₁ e₁, (x₁, d₁, y₁, e₁) ∈ SetM.run (entry_f ω r c x d y e) →
          SetM.run (circ_f ω x d y e x₁ d₁ y₁ e₁) = ∅ := by
  rintro r ω c x d y e ⟨hr, ⟨hxc, lx, hlx, hx, hyc, ly, hly, hy⟩, hspeed, hed⟩
    x₁ d₁ y₁ e₁ hentry
  -- the negotiated geometry
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : ‖d‖ = r * |ω| := speed_radius r ω d hr.le hspeed
  have hoff : ∀ (z v : Vec2) (l : ℝ), 0 ≤ l → z + l • v = c → ‖z - c‖ = l * ‖v‖ := by
    intro z v l hl hz
    rw [← hz, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
  have hxl := hoff x d lx hlx hx
  have hyl := hoff y e ly hly hy
  rw [hxc, hd] at hxl
  rw [hyc, hed, hd] at hyl
  have hlx' : lx * |ω| = √3 :=
    mul_right_cancel₀ hr.ne' (by linarith : lx * |ω| * r = √3 * r)
  have hly' : ly * |ω| = √3 :=
    mul_right_cancel₀ hr.ne' (by linarith : ly * |ω| * r = √3 * r)
  have hωpos : 0 < |ω| := by
    by_contra h
    have h0 : |ω| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg ω)
    rw [h0, mul_zero] at hlx'
    linarith
  have hω : ω ≠ 0 := abs_pos.mp hωpos
  have hlpos : 0 < lx := by
    by_contra h
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp h)) hωpos.le]
  obtain rfl : lx = ly := mul_right_cancel₀ hωpos.ne' (by linarith)
  have hd0 : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; positivity)
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [hed, hd]; positivity)
  -- the end of the entry is the tangent point reached after a turn of `π / 3`
  simp only [entry_f, entryEvol, mem_run_bind] at hentry
  obtain ⟨⟨xa, da, ya, ea⟩, hevo₁, hrest⟩ := hentry
  by_cases hrad : ‖xa - c‖ ^ 2 = r ^ 2
  swap
  · simp only [hrad, ↓reduceIte, mem_run_bind] at hrest
    obtain ⟨_, h, _⟩ := hrest
    exact h.elim
  simp only [hrad, ↓reduceIte, mem_run_pure, Prod.mk.injEq] at hrest
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hrest
  obtain ⟨T₁, hT₁, path₁, ⟨hinit₁, -, hODE₁⟩, hend₁⟩ := (mem_evolve_iff _ _ _ _).mp hevo₁
  have hsol₁ := flight_solution (-ω) T₁ path₁ x d y e (neg_ne_zero.mpr hω) hT₁ hinit₁ hODE₁
  rw [hend₁] at hsol₁
  simp only [circularTrajectory, Prod.mk.injEq] at hsol₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hsol₁
  rw [entry_motion_norm_sq r ω T₁ x d c hω hxc ⟨lx, hlx, hx⟩ hd] at hrad
  have hsum : Real.cos (|ω| * T₁) + √3 * Real.sin (|ω| * T₁) = 2 := by
    have := mul_left_cancel₀ (pow_ne_zero 2 hr.ne') (hrad.trans (mul_one (r ^ 2)).symm)
    linarith
  have hcs := Real.sin_sq_add_cos_sq (|ω| * T₁)
  have hsq : (Real.cos (|ω| * T₁) - 1 / 2) ^ 2 + (Real.sin (|ω| * T₁) - √3 / 2) ^ 2 = 0 := by
    linear_combination hcs - hsum + h3sq / 4
  have hcos₁ : Real.cos (|ω| * T₁) = 1 / 2 := by
    have : (Real.cos (|ω| * T₁) - 1 / 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.cos (|ω| * T₁) - 1 / 2), sq_nonneg (Real.sin (|ω| * T₁) - √3 / 2)]
    linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this]
  have hsin₁ : Real.sin (|ω| * T₁) = √3 / 2 := by
    have : (Real.sin (|ω| * T₁) - √3 / 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.cos (|ω| * T₁) - 1 / 2), sq_nonneg (Real.sin (|ω| * T₁) - √3 / 2)]
    linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this]
  have hq : (lx * ω) ^ 2 = 3 := by rw [mul_pow, ← sq_abs ω, ← mul_pow, hlx', h3sq]
  have hC₁ : Real.cos (ω * T₁) = 1 / 2 := by rw [cos_abs_mul]; exact hcos₁
  have hS₁ : Real.sin (ω * T₁) = lx * ω / 2 := by
    have hturn := turn_sin lx ω T₁ hlx'
    rw [hsin₁] at hturn
    have hq0 : lx * ω ≠ 0 := mul_ne_zero hlpos.ne' hω
    apply mul_left_cancel₀ hq0
    linear_combination hturn + h3sq / 2 - hq / 2
  -- the circle and its end test
  rw [Set.eq_empty_iff_forall_notMem]
  intro res hres
  simp only [circ_f, circEvol, mem_run_bind] at hres
  obtain ⟨⟨xb, db, yb, eb⟩, hevo, hfin⟩ := hres
  have hready : ExitReadyPair x d y e (xb, db, yb, eb) := by
    obtain ⟨_, h, -⟩ := hfin
    exact h
  obtain ⟨T, hT, path, ⟨hinit, hdom, hODE⟩, hend⟩ := (mem_evolve_iff _ _ _ _).mp hevo
  have hpath : ∀ t ∈ Set.Icc 0 T, path t = circularTrajectory ω
      (x + displacement (-ω) T₁ d) (rotate (-ω) T₁ d)
      (y + displacement (-ω) T₁ e) (rotate (-ω) T₁ e) t := by
    intro t ht
    exact flight_solution ω t path _ _ _ _ hω ht.1 hinit
      (fun τ hτ => (hODE τ ⟨hτ.1, hτ.2.trans ht.2⟩).mono (Set.Icc_subset_Icc_right ht.2))
  -- at the end, the test forces a turn of more than `π / 3` on the circle
  have hfinal := (hpath T ⟨hT, le_rfl⟩).symm.trans hend
  simp only [circularTrajectory, Prod.mk.injEq] at hfinal
  obtain ⟨hxb, hdb, -, -⟩ := hfinal
  obtain ⟨hXT, hDT⟩ := circle_frame c x d lx ω T₁ T hω hx hC₁ hS₁
  obtain ⟨l', m, hl', hm, hmeet, -⟩ := hready
  have hnot := not_ready_of_frame c x d xb db lx ω _ _ hlpos hω hd0 hx (hxb.symm.trans hXT)
    (hdb.symm.trans hDT) ⟨l', m, hl', hm, hmeet⟩
  obtain ⟨hγT, hδT⟩ := frame_angles lx ω T hlx'
  rw [hγT, hδT] at hnot
  have hpi := Real.pi_pos
  have hψT : Real.pi / 3 < |ω| * T := by
    by_contra hle
    have hle := not_lt.mp hle
    have h0 := mul_nonneg hωpos.le hT
    apply hnot
    constructor
    · apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith
    · exact mul_nonpos_of_nonneg_of_nonpos h3.le
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  -- so at an earlier time both aircraft are strictly inside the ready set
  set tstar := min T ((Real.pi / 3 + Real.pi / 4) / |ω|) with htstar
  have htmem : tstar ∈ Set.Icc 0 T := ⟨le_min hT (by positivity), min_le_left _ _⟩
  have hangle : |ω| * tstar = min (|ω| * T) (Real.pi / 3 + Real.pi / 4) := by
    rw [htstar, mul_min_of_nonneg _ _ hωpos.le]
    congr 1
    field_simp
  have hψ₁ : 0 < |ω| * tstar - Real.pi / 3 := by
    rw [hangle]
    have : Real.pi / 3 < min (|ω| * T) (Real.pi / 3 + Real.pi / 4) := lt_min hψT (by linarith)
    linarith
  have hψ₂ : |ω| * tstar - Real.pi / 3 ≤ Real.pi / 4 := by
    rw [hangle]
    linarith [min_le_right (|ω| * T) (Real.pi / 3 + Real.pi / 4)]
  have hcos : 0 < Real.cos (|ω| * tstar - Real.pi / 3) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith
  have hsin : 0 < Real.sin (|ω| * tstar - Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi hψ₁ (by linarith)
  obtain ⟨hXs, hDs⟩ := circle_frame c x d lx ω T₁ tstar hω hx hC₁ hS₁
  obtain ⟨hYs, hEs⟩ := circle_frame c y e lx ω T₁ tstar hω hy hC₁ hS₁
  obtain ⟨hγs, hδs⟩ := frame_angles lx ω tstar hlx'
  have hγpos : 0 < (Real.cos (ω * tstar) + lx * ω * Real.sin (ω * tstar)) / 2 := by
    rw [hγs]
    exact hcos
  have hδpos : 0 < lx * ω * ((Real.sin (ω * tstar) - lx * ω * Real.cos (ω * tstar)) / 2) := by
    rw [hδs]
    exact mul_pos h3 hsin
  have hU : RayCross x d (path tstar).1 (path tstar).2.1 ∧
      RayCross y e (path tstar).2.2.1 (path tstar).2.2.2 := by
    rw [hpath tstar htmem]
    exact ⟨rayCross_of_frame c x d _ _ lx ω _ _ hlpos hω hd0 hx hXs hDs hγpos hδpos,
      rayCross_of_frame c y e _ _ lx ω _ _ hlpos hω he0 hy hYs hEs hγpos hδpos⟩
  have hS : ∀ st : Vec2 × Vec2 × Vec2 × Vec2,
      RayCross x d st.1 st.2.1 ∧ RayCross y e st.2.2.1 st.2.2.2 →
        ExitReadyPair x d y e (st.1, st.2.1, st.2.2.1, st.2.2.2) := by
    rintro st ⟨h1, h2⟩
    obtain ⟨l1, m1, hl1, hm1, he1⟩ := rays_meet_of_rayCross h1
    obtain ⟨l2, m2, hl2, hm2, he2⟩ := rays_meet_of_rayCross h2
    exact ⟨l1, m1, hl1, hm1, he1, l2, m2, hl2, hm2, he2⟩
  have hint : path tstar ∈ interior
      {st : Vec2 × Vec2 × Vec2 × Vec2 | ExitReadyPair x d y e (st.1, st.2.1, st.2.2.1, st.2.2.2)} :=
    interior_maximal (fun st hst => hS st hst) (isOpen_rayCross_pair x d y e) hU
  rcases hdom tstar htmem with hno | hfr
  · exact hno (hS _ hU)
  · exact hfr.2 hint

end FM09
