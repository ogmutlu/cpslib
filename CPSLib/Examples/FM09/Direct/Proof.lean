import CPSLib.Examples.FM09.Direct.Model
import CPSLib.Examples.FM09.Lemmas

/-!
# Roundabout Collision Avoidance Case Study (FM09): proofs of the programs' safety

This file imports the programs and the shared lemmas (`CPSLib.Examples.FM09.Lemmas`), not
`Challenge.lean`, and proves the three claims with intrinsic contracts: each phase of a maneuver
gets a `@[spec]` lemma from the shared flight facts, and an annotated copy of each program
(`ntrm_many'`, `ftrm_many'`, `ftrmPrefix_many'`), equal to it by `rfl`, carries the loop
invariant.
-/

noncomputable section

open CPSLib
open Std.WP
open scoped RealInnerProductSpace
set_option experimental.vcgen true
set_option experimental.intrinsic true

namespace FM09.Direct

open TwoAircraft

@[spec] theorem agree_spec : ⦃True⦄ agree ⦃fun _ => True⦄ := by
  constructor
  intro _ _ _
  trivial

/-- A single free-flight segment, with the same domain as the model. -/
def freeStep_many {n : ℕ} (p : ℝ) (ω : Fin n → ℝ) (x d : Fin n → Vec2) :=
  evolve (flightQODE ω) (fun (x, _) => SeparatedMany p x) (x, d)

@[spec] theorem freeStep_many_spec {n : ℕ} (p : ℝ) (ω : Fin n → ℝ) (x d : Fin n → Vec2) :
    ⦃SeparatedMany p x⦄ freeStep_many p ω x d ⦃fun (xr, _) => SeparatedMany p xr⦄ := by
  exact ⟨fun hpre => dW (ode := flightQODE ω)
    (pre := fun (x, _) => SeparatedMany p x) (fun _ hdomain => hdomain) (x, d) hpre⟩

/-- The free-flight loop with its mutual-separation invariant. -/
def free_many' {n : ℕ} (p : ℝ) (x d : Fin n → Vec2) : SetM ((Fin n → Vec2) × (Fin n → Vec2))
    requires SeparatedMany p x
    ensures (xr, _) => SeparatedMany p xr
    := do
  let mut (x, d) := (x, d)
  let iterations ← choose ℕ
  for _ in [:iterations]
      invariant _pref _suff => SeparatedMany p x do
    let ω ← choose (Fin n → ℝ)
    (x, d) ← freeStep_many p ω x d
  return (x, d)

theorem free_many_eq {n : ℕ} (p : ℝ) (x d : Fin n → Vec2) :
    freeFlight p x d = free_many' p x d := by
  rfl

/-- The unrestricted circular phase, with parameters used by its contract. -/
def circStep_many {n : ℕ} (_p ω : ℝ) (_c : Vec2) (x d : Fin n → Vec2) :=
  evolve (flightQODE (fun _ => ω)) (fun _ => True) (x, d)

@[spec] theorem circStep_many_spec {n : ℕ} (p ω : ℝ) (c : Vec2) (x d : Fin n → Vec2) :
    ⦃RMany ω c x d ∧ SeparatedMany p x⦄ circStep_many p ω c x d
    ⦃fun (xr, _) => SeparatedMany p xr⦄ := by
  exact ⟨fun hpre => circ_many_safe p ω c (fun _ => True) x d hpre⟩

/-- Compose free flight, shared agreement, instant entry, and circular flight. -/
def ntrm_many' {n : ℕ} (p : ℝ) (x d : Fin n → Vec2) : SetM (Fin n → Vec2)
    requires SeparatedMany p x
    ensures xr => SeparatedMany p xr
    := do
  let mut (x, d) := (x, d)
  let iterations ← choose ℕ
  for _ in [:iterations]
      invariant _pref _suff => SeparatedMany p x do
    (x, d) ← free_many' p x d
    let (ω, c) ← agree
    d := entryNtrm ω c x
    (x, d) ← circStep_many p ω c x d
  return x
where finally
  | spec => all_goals simp_all [entryNtrm]

theorem ntrm_many_eq {n : ℕ} (p : ℝ) (x d : Fin n → Vec2) : ntrmProg p x d = ntrm_many' p x d := by
  rfl

/-- For any fleet size, initially mutually separated aircraft remain separated after NTRM. -/
theorem ntrm_safe :
    ∀ (n : ℕ) (p : ℝ) (x d : Fin n → Vec2), SeparatedMany p x →
      ∀ res ∈ SetM.run (ntrmProg p x d), SeparatedMany p res := by
  intro n p x d hpre res hrun
  exact (ntrm_many'.spec p x d).le_wp hpre res hrun

/-! ## Synchronized FTRM

The phases are proved for a fleet of any size; the claims are about two aircraft. -/

section

def entrySafeStep_many {n : ℕ} (_p _r ω : ℝ) (_c : Vec2) (x d : Fin n → Vec2) :=
  evolve (flightQODE (fun _ => -ω)) (fun _ => True) (x, d)

@[spec] theorem entryEvol_many_spec {n : ℕ} (p r ω : ℝ) (c : Vec2) (x d : Fin n → Vec2) :
    ⦃0 ≤ p ∧ 0 ≤ r ∧ ConditionC r c x d ∧ (∀ i, (r * ω) ^ 2 = ‖d i‖ ^ 2) ∧
      EqualSpeeds d ∧ SeparatedMany (far p r) x⦄
    entrySafeStep_many p r ω c x d
    ⦃fun (xr, dr) => SeparatedMany p xr ∧
      ((∀ i, ‖xr i - c‖ ^ 2 = r ^ 2) → RMany ω c xr dr) ∧
      (∀ i, ‖dr i‖ = ‖d i‖)⦄ := by
  constructor
  rintro ⟨hp, hr, hc, hs, heq, hsep⟩ ⟨xr, dr⟩ hrun
  have hpair (i j : Fin n) : (xr i, dr i, xr j, dr j) ∈
      SetM.run (evolve (flight (-ω) (-ω)) (fun _ => True) (x i, d i, x j, d j)) :=
    flight_many_pair (fun _ => -ω) (fun _ => True) x d i j (xr, dr) hrun
  have hC (i j : Fin n) : C r (x i) (d i) (x j) (d j) c := by
    obtain ⟨hi, li, hli, hxi⟩ := hc i
    obtain ⟨hj, lj, hlj, hxj⟩ := hc j
    exact ⟨hi, li, hli, hxi, hj, lj, hlj, hxj⟩
  refine ⟨?_, ?_, flight_many_speeds (fun _ : Fin n => -ω) (fun _ => True) x d (xr, dr) hrun⟩
  · intro i j hij
    exact unrestricted_entry_safe p r ω c (x i) (d i) (x j) (d j)
      hp hr (hC i j) (hs i) (heq j i) (hsep i j hij) (fun _ => True)
      (xr i, dr i, xr j, dr j) (hpair i j)
  · intro hreach i
    exact (unrestricted_entry_tangent r ω c (x i) (d i) (x i) (d i) hr
      (hC i i) (hs i) rfl (xr i, dr i, xr i, dr i) (hpair i i) (hreach i)).1
def freeSafeStep_many {n : ℕ} (p r : ℝ) (ω : Fin n → ℝ) (x d : Fin n → Vec2) :=
  freeStep_many (far p r) ω x d

@[spec] theorem freeSafeStep_many_spec {n : ℕ} (p r : ℝ) (ω : Fin n → ℝ)
    (x d : Fin n → Vec2) :
    ⦃0 ≤ p ∧ 0 ≤ r ∧ SeparatedMany p x⦄ freeSafeStep_many p r ω x d
    ⦃fun (xr, dr) => SeparatedMany p xr ∧ ∀ i, ‖dr i‖ = ‖d i‖⦄ := by
  constructor
  rintro ⟨hp, hr, _⟩
  apply SetM.wp_and
  · exact dW (ode := flightQODE ω) (pre := fun _ => True)
      (fun (xr, _) hdom i j hij => separated_of_far p r (xr i) (xr j) hp hr (hdom i j hij))
      (x, d) trivial
  · intro res hrun
    exact flight_many_speeds ω _ x d res hrun

def free_safe_many {n : ℕ} (p r : ℝ) (x d₀ : Fin n → Vec2) :
    SetM ((Fin n → Vec2) × (Fin n → Vec2))
    requires 0 ≤ p ∧ 0 ≤ r ∧ SeparatedMany p x
    ensures (xr, dr) => SeparatedMany p xr ∧ ∀ i, ‖dr i‖ = ‖d₀ i‖
    := do
  let mut (x, d) := (x, d₀)
  let iterations ← choose ℕ
  for _ in [:iterations]
      invariant _pref _suff =>
        0 ≤ p ∧ 0 ≤ r ∧ SeparatedMany p x ∧ ∀ i, ‖d i‖ = ‖d₀ i‖ do
    let ω ← choose (Fin n → ℝ)
    (x, d) ← freeSafeStep_many p r ω x d
  return (x, d)

def agree_f_many' {n : ℕ} (p : ℝ) (x d : Fin n → Vec2) : SetM (ℝ × Vec2 × ℝ)
    requires True
    ensures (ω, c, r) => 0 ≤ r ∧ ConditionC r c x d ∧ SeparatedMany (far p r) x ∧
      ∀ i, (r * ω) ^ 2 = ‖d i‖ ^ 2
    := do
  let c ← choose Vec2
  let r ← chooseFrom {r : ℝ | r > 0}
  ensure (ConditionC r c x d)
  unless SeparatedMany (far p r) x do abort
  let ω ← choose ℝ
  unless ∀ i, (r * ω) ^ 2 = ‖d i‖ ^ 2 do abort
  return (ω, c, r)
where finally
  | spec => all_goals grind [SetM.run]

def entry_f_many' {n : ℕ} (p r ω : ℝ) (c : Vec2) (x d : Fin n → Vec2) :
    SetM ((Fin n → Vec2) × (Fin n → Vec2))
    requires 0 ≤ p ∧ 0 ≤ r ∧ ConditionC r c x d ∧ (∀ i, (r * ω) ^ 2 = ‖d i‖ ^ 2) ∧
      EqualSpeeds d ∧ SeparatedMany (far p r) x
    ensures (xr, dr) => RMany ω c xr dr ∧ SeparatedMany p xr ∧ ∀ i, ‖dr i‖ = ‖d i‖
    := do
  let (x, d) ← entrySafeStep_many p r ω c x d
  unless ∀ i, ‖x i - c‖ ^ 2 = r ^ 2 do abort
  return (x, d)

def circSafeStep_many {n : ℕ} (_p ω : ℝ) (_c : Vec2) (x d : Fin n → Vec2) :=
  evolve (flightQODE (fun _ => ω)) (fun _ => True) (x, d)

@[spec] theorem circEvol_many_spec {n : ℕ} (p ω : ℝ) (c : Vec2) (x d : Fin n → Vec2) :
    ⦃RMany ω c x d ∧ SeparatedMany p x⦄ circSafeStep_many p ω c x d
    ⦃fun (xr, dr) => RMany ω c xr dr ∧ SeparatedMany p xr ∧ ∀ i, ‖dr i‖ = ‖d i‖⦄ := by
  constructor
  rintro ⟨hR, hsep⟩ ⟨xr, dr⟩ hrun
  refine ⟨?_, circ_many_safe p ω c (fun _ => True) x d ⟨hR, hsep⟩ (xr, dr) hrun,
    flight_many_speeds (fun _ : Fin n => ω) (fun _ => True) x d (xr, dr) hrun⟩
  intro i
  exact (R_preserved ω c (fun _ => True) (x i, d i, x i, d i) ⟨hR i, hR i⟩
    (xr i, dr i, xr i, dr i)
    (flight_many_pair (fun _ => ω) (fun _ => True) x d i i (xr, dr) hrun)).1

def exitSafeStep_many {n : ℕ} (_p _ω : ℝ) (_c : Vec2) (x d : Fin n → Vec2) :=
  evolve (flightQODE (fun _ => 0)) (fun _ => True) (x, d)

@[spec] theorem exitEvol_many_spec {n : ℕ} (p ω : ℝ) (c : Vec2)
    (x d : Fin n → Vec2) :
    ⦃RMany ω c x d ∧ SeparatedMany p x⦄ exitSafeStep_many p ω c x d
    ⦃fun (xr, dr) => SeparatedMany p xr ∧ ∀ i, ‖dr i‖ = ‖d i‖⦄ := by
  constructor
  rintro ⟨hR, hsep⟩ ⟨xr, dr⟩ hrun
  refine ⟨?_, flight_many_speeds (fun _ : Fin n => 0) (fun _ => True) x d (xr, dr) hrun⟩
  intro i j hij
  exact pairwise_AC7 p ω c (x i) (d i) (x j) (d j) ⟨⟨hR i, hR j⟩, hsep i j hij⟩
    (xr i) (dr i) (xr j) (dr j)
    (flight_many_pair (fun _ => 0) (fun _ => True) x d i j (xr, dr) hrun)

def ftrm_many' {n : ℕ} (p r : ℝ) (x₀ d₀ : Fin n → Vec2) : SetM (FtrmResult n)
    requires 0 ≤ p ∧ 0 ≤ r ∧ EqualSpeeds d₀ ∧ SeparatedMany p x₀
    ensures res => 0 ≤ res.r ∧ EqualSpeeds res.d ∧ SeparatedMany p res.x
    := do
  let mut (x, d) := (x₀, d₀)
  let mut r := r
  let iterations ← choose ℕ
  for _ in [:iterations]
      invariant _pref _suff => 0 ≤ p ∧ 0 ≤ r ∧ EqualSpeeds d ∧ SeparatedMany p x do
    (x, d) ← free_safe_many p r x d
    let (ω, c, r_new) ← agree_f_many' p x d
    r := r_new
    (x, d) ← entry_f_many' p r ω c x d
    (x, d) ← circSafeStep_many p ω c x d
    (x, d) ← exitSafeStep_many p ω c x d
  return { x, d, r }
where finally
  | spec => all_goals simp_all [EqualSpeeds]; all_goals grind

theorem ftrm_many_eq (p r : ℝ) (x d : Fin 2 → Vec2) :
    ftrmProg p r x d = ftrm_many' p r x d := rfl

@[spec] theorem ftrm_many_spec (p r : ℝ) (x d : Fin 2 → Vec2) :
    ⦃0 ≤ p ∧ 0 ≤ r ∧ EqualSpeeds d ∧ SeparatedMany p x⦄ ftrmProg p r x d
    ⦃fun res => 0 ≤ res.r ∧ EqualSpeeds res.d ∧ SeparatedMany p res.x⦄ :=
  ftrm_many'.spec p r x d

def ftrmPrefix_many' {n : ℕ} (p r : ℝ) (k : Fin 5) (x d : Fin n → Vec2) :
    SetM (Fin n → Vec2)
    requires 0 ≤ p ∧ 0 ≤ r ∧ EqualSpeeds d ∧ SeparatedMany p x
    ensures xr => SeparatedMany p xr
    := do
  let (x, d) ← free_safe_many p r x d
  if k = 0 then return x
  let (ω, c, r) ← agree_f_many' p x d
  if k = 1 then return x
  let (x, d) ← entrySafeStep_many p r ω c x d
  if k = 2 then return x
  unless ∀ i, ‖x i - c‖ ^ 2 = r ^ 2 do abort
  let (x, d) ← circSafeStep_many p ω c x d
  if k = 3 then return x
  let (x, _) ← exitSafeStep_many p ω c x d
  return x
where finally
  | spec => all_goals simp_all [EqualSpeeds]; all_goals grind

theorem ftrmPrefix_many_eq (p r : ℝ) (k : Fin 5) (x d : Fin 2 → Vec2) :
    ftrmPrefixProg p r k x d = ftrmPrefix_many' p r k x d := rfl

@[spec] theorem ftrmPrefix_many_spec (p r : ℝ) (k : Fin 5) (x d : Fin 2 → Vec2) :
    ⦃0 ≤ p ∧ 0 ≤ r ∧ EqualSpeeds d ∧ SeparatedMany p x⦄ ftrmPrefixProg p r k x d
    ⦃fun xr => SeparatedMany p xr⦄ := ftrmPrefix_many'.spec p r k x d

theorem ftrm_end_safe :
    ∀ (p r : ℝ) (x d : Fin 2 → Vec2),
      0 ≤ p ∧ EqualSpeeds d ∧ 0 < r ∧ SeparatedMany (far p r) x →
        ∀ res ∈ SetM.run (ftrmProg p r x d), SeparatedMany p res.x := by
  intro p r x d ⟨hp, hspeed, hr, hfar⟩ res hrun
  have hsep : SeparatedMany p x := by
    intro i j hij
    exact separated_of_far p r (x i) (x j) hp hr.le (hfar i j hij)
  exact ((ftrm_many_spec p r x d).le_wp ⟨hp, hr.le, hspeed, hsep⟩ res hrun).2.2

theorem ftrm_throughout_safe :
    ∀ (p r : ℝ) (x d : Fin 2 → Vec2),
      0 ≤ p ∧ EqualSpeeds d ∧ 0 < r ∧ SeparatedMany (far p r) x →
        ∀ st ∈ SetM.run (ftrmProg p r x d), ∀ k : Fin 5,
          ∀ res ∈ SetM.run (ftrmPrefixProg p st.r k st.x st.d), SeparatedMany p res := by
  intro p r x d ⟨hp, hspeed, hr, hfar⟩ st hrun k res hprefix
  have hsep : SeparatedMany p x := by
    intro i j hij
    exact separated_of_far p r (x i) (x j) hp hr.le (hfar i j hij)
  obtain ⟨hr', hs', hsep'⟩ := (ftrm_many_spec p r x d).le_wp ⟨hp, hr.le, hspeed, hsep⟩ st hrun
  exact (ftrmPrefix_many_spec p st.r k st.x st.d).le_wp ⟨hp, hr', hs', hsep'⟩ res hprefix

end

end FM09.Direct
