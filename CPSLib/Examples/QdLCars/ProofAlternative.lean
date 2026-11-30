import CPSLib.Core.QODE
import CPSLib.Tactic.OdeDeriv

noncomputable section

open CPSLib
open Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true

namespace QdLCars.Alternative

abbrev Car := Nat
abbrev CarState := ℝ × ℝ × ℝ

structure Result where
  active : Finset Car
  x : Car → ℝ

@[simp] def x (f : Car → CarState) (car : Car) : ℝ := (f car).1
@[simp] def v (f : Car → CarState) (car : Car) : ℝ := (f car).2.1
@[simp] def a (f : Car → CarState) (car : Car) : ℝ := (f car).2.2

@[simp] def motion (active : Finset Car) :
    Set Car × ((Car → CarState) → (Car → CarState)) :=
  (active, fun f => fun car =>
              (v f car, a f car, 0))

@[simp] def domain (_ : Car → CarState) : Prop := True

@[reducible] def Ordered (f : Car → CarState) (i j : Car) : Prop :=
  x f i < x f j ∧ v f i ≤ v f j ∧ a f i ≤ a f j

@[simp] def invariant (active : Finset Car) (f : Car → CarState) : Prop :=
  ∀ i ∈ active, ∀ j ∈ active,
    i ≠ j → Ordered f i j ∨ Ordered f j i

@[simp] def aGap (i j : Car) (f : Car → CarState) : ℝ :=
  a f i - a f j

@[simp] def vGap (i j : Car) (f : Car → CarState) : ℝ :=
  v f i - v f j

@[simp] def xGap (i j : Car) (f : Car → CarState) : ℝ :=
  x f i - x f j

@[simp] def vGap' (i j : Car) (f : Car → CarState) : ℝ :=
  a f i - a f j

@[simp] def xGap' (i j : Car) (f : Car → CarState) : ℝ :=
  v f i - v f j

theorem ordered_preserved (active : Finset Car) (i j : Car)
    (hi : i ∈ active) (hj : j ∈ active) :
    (fun f => Ordered f i j)
    [[evolve (motion active) domain]]
    (fun f => Ordered f i j) := by
  apply dC (cut := fun f => aGap i j f ≤ 0)
  · apply dIle (aGap i j) (fun _ => 0)
    · ode_deriv [aGap, a, motion]
    · grind only [aGap]
    · simp
  · apply dC (cut := fun f => vGap i j f ≤ 0)
    · apply dIle (vGap i j) (vGap' i j)
      · ode_deriv [vGap, vGap', v, a, motion]
      · grind only [vGap]
      · grind only [aGap, vGap']
    · apply dC (cut := fun f => xGap i j f < 0)
      · apply dIlt (xGap i j) (xGap' i j)
        · ode_deriv [xGap, xGap', x, v, a, motion]
        · grind only [xGap]
        · grind only [vGap, xGap']
      · apply dW
        grind only [aGap, xGap, vGap]

theorem motion_preserves_invariant (active : Finset Car) :
    invariant active
    [[evolve (motion active) domain]]
    invariant active := by
  rw [Ensures.iff_run]
  intro f hInvariant f' hEvolution i hi j hj hij
  rcases hInvariant i hi j hj hij with hForward | hBackward
  · exact Or.inl (ordered_preserved active i j hi hj
      f hForward f' hEvolution)
  · exact Or.inr (ordered_preserved active j i hj hi
      f hBackward f' hEvolution)

@[spec] theorem motionStep_spec (active : Finset Car) (f : Car → CarState) :
    ⦃invariant active f⦄
    evolve (motion active) domain f
    ⦃invariant active⦄ := by
  exact ⟨motion_preserves_invariant active f⟩

def prog (active : Finset Car) (f : Car → CarState) : SetM Result
    requires invariant active f
    ensures res => ∀ i ∈ res.active, ∀ j ∈ res.active, i ≠ j → res.x i ≠ res.x j
    := do
  let mut active := active
  let mut f := f
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => invariant active f do
    let i ← chooseFrom {i | i ∉ active}
    active := insert i active
    unless (∀ j ∈ active, i ≠ j →
        Ordered f i j ∨ Ordered f j i) do abort
    f ← evolve (motion active) domain f
  return { active, x := fun car => x f car }
where finally
  | spec => all_goals grind [invariant, x]

theorem dccs_collision_free :
    ∀ active f, invariant active f →
      ∀ res ∈ SetM.run (prog active f),
        ∀ i ∈ res.active, ∀ j ∈ res.active, i ≠ j → res.x i ≠ res.x j := by
  intro active f hinv res hrun
  exact (prog.spec active f).le_wp hinv res hrun


namespace AnotherAlternative

-- structure Car where
--   id : ℕ
--   x : ℝ
--   v : ℝ
--   a : ℝ

-- def x (c : Car) := c.x
-- def v (c : Car) := c.v
-- def a (c : Car) := c.a

-- abbrev xva := (Car → ℝ) × (Car → ℝ) × (Car → ℝ)

-- def motion (cars : Finset Car) : Set Car × (xva → xva) :=
--   (cars, fun (_x, v, a) => (v, a, 0))

-- @[reducible] def Ordered (i j : Car) : Prop :=
--   i.x < j.x ∧ i.v ≤ j.v ∧ i.a ≤ j.a

-- def prog (cars : Finset Car) := do
--   let mut cars := cars
--   let n ← choose ℕ
--   for _ in [:n] do
--     let newCar ← choose Car
--     unless ∃ c ∈ cars, c.id = newCar.id do abort
--     unless (∀ c ∈ cars, Ordered newCar c ∨ Ordered c newCar) do abort
--     cars := insert newCar cars
--     let (x, v, a) ← evolve (motion cars.toFinset) (fun _ => True) (x, v, a)
--     for car in cars do

--   return cars


structure Car where
  x : ℝ
  v : ℝ
  a : ℝ

abbrev CarId := ℕ

def x (cars : CarId → Car) (i : CarId) := (cars i).x
def v (cars : CarId → Car) (i : CarId) := (cars i).v
def a (cars : CarId → Car) (i : CarId) := (cars i).a

abbrev xva := (CarId → ℝ) × (CarId → ℝ) × (CarId → ℝ)

def motion (cars : Finset CarId) : Set CarId × (xva → xva) :=
  (cars, fun (_x, v, a) => (v, a, 0))

@[reducible] def Ordered (i j : Car) : Prop :=
  i.x < j.x ∧ i.v ≤ j.v ∧ i.a ≤ j.a

def prog (idS : Finset CarId) (cars : CarId → Car) := do
  let mut (idS, cars) := (idS, cars)
  let n ← choose ℕ
  for _ in [:n] do
    let i ← chooseFrom {i | i ∉ idS}
    idS := insert i idS
    let (x, v, a) ← evolve (motion idS) (fun _ => True) (x cars, v cars, a cars)
    cars := fun i => { x := x i, v := v i, a := a i}
  return cars


end AnotherAlternative

end QdLCars.Alternative
