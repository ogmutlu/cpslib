import CPSLib.Examples.FM11.Defs
import CPSLib.Core.SetMWP
import Std.Internal.ForIn.Lemmas

/-!
# Highway Car Control Case Study (FM11): shared lemmas

Facts about safe following and the population changes of `CPSLib.Examples.FM11.Defs` that both
proofs use, `Direct/Proof.lean` and `Structured/Proof.lean`. Nothing here is about the motion:
each formulation proves its own flow facts.

- Safe following is reflexive and, for cars in lane order, transitive (`behind_refl`,
  `behind_trans`).
- The choices FM11's controllers allow: of a follower behind a given leader (`FollowerChoice`) and
  of a car in a lane (`CarChoice`); a car's choice is a follower's choice behind every car ahead
  of it in a safe lane (`carChoice_follower`).
- In a safe lane every car is safely behind every car ahead (`laneSafe_pairwise`), so behind
  all its successive leaders (`laneSafe_star`).
- Deleting and creating cars keeps every lane safe (`delete_l'`, `create_l'`).
-/

noncomputable section

open CPSLib
open Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true
namespace FM11

theorem behind_refl (b B : ℝ) (x v : Car → ℝ) (i : Car) : i.IsBehind i b B x v := by
  simp [Car.IsBehind]

/-- The algebraic transitivity used in FM11 Appendix A.2, Lemma 2. -/
theorem behind_trans (b B : ℝ) (hb : 0 < b) (hbB : b ≤ B)
    (x v : Car → ℝ) (i j k : Car)
    (hij : i.IsBehind j b B x v) (hjk : j.IsBehind k b B x v) :
    i.IsBehind k b B x v := by
  by_cases heq : i = j
  · simpa [heq] using hjk
  · by_cases heq' : j = k
    · simpa [← heq'] using hij
    · have hstop := div_le_div_of_nonneg_left (sq_nonneg (v j))
        (show 0 < 2 * b by positivity) (show 2 * b ≤ 2 * B by linarith)
      rcases hij.2 heq with ⟨hxij, hsij, hvi, hvj⟩
      grind

@[reducible] def FollowerChoice (A b B ε : ℝ) (f l : Car)
    (x v : Car → ℝ) (af : ℝ) : Prop :=
  (-B ≤ af ∧ af ≤ -b) ∨
  (Safe_ε A b B ε x v f l ∧ -B ≤ af ∧ af ≤ A) ∨
  (v f = 0 ∧ af = 0)

theorem laneSafe_pairwise (cars : Finset Car) (b B : ℝ) (hb : 0 < b) (hbB : b ≤ B)
    (x v : Car → ℝ) (hsafe : LaneSafe cars b B x v) :
    ∀ i ∈ cars, ∀ l ∈ cars, x i ≤ x l → i.IsBehind l b B x v := by
  classical
  intro i
  induction i using
      (measure (fun i : Car => (cars.filter (fun k => x i < x k)).card)).wf.induction with
  | h i ih =>
    intro hi l hl hil
    by_cases heq : i = l
    · simpa [heq] using behind_refl b B x v l
    · have hil' : x i < x l := lt_of_le_of_ne hil (hsafe.2.1 i hi l hl heq)
      obtain ⟨j, hj, hmin⟩ := (cars.filter (fun k => x i < x k)).exists_min_image x
        ⟨l, Finset.mem_filter.mpr ⟨hl, hil'⟩⟩
      simp only [Finset.mem_filter] at hj hmin
      have hleader : j.IsLeaderOf i cars x := by
        apply And.intro hi
        apply And.intro hj.1
        apply And.intro hj.2
        intro k hk hneq
        by_cases hki : x k < x i
        · exact Or.inl hki
        · have hik : x i < x k := lt_of_le_of_ne (le_of_not_gt hki)
            (hsafe.2.1 i hi k hk hneq.1.symm)
          exact Or.inr (lt_of_le_of_ne (hmin k ⟨hk, hik⟩)
            (hsafe.2.1 j hj.1 k hk hneq.2.symm))
      have hsub : cars.filter (fun k => x j < x k) ⊆ cars.filter (fun k => x i < x k) := by
        intro k hk
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hk).1, hj.2.trans (Finset.mem_filter.mp hk).2⟩
      have hrank : (cars.filter (fun k => x j < x k)).card <
          (cars.filter (fun k => x i < x k)).card :=
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
          ⟨j, Finset.mem_filter.mpr hj, by simp⟩)
      exact behind_trans b B hb hbB x v i j l (hsafe.2.2 i hi j hj.1 hleader)
        (ih j hrank hj.1 l hl (hmin l ⟨hl, hil'⟩))

/-- The cars reached from `i` by following leaders `n` times, for some `n`: FM11's `L*(i)`. They
are in the lane and not behind `i`. -/
def leaders' (cars : Finset Car) (x : Car → ℝ) (i : Car) : SetM Car
    requires i ∈ cars
    ensures k => k ∈ cars ∧ x i ≤ x k
    := do
  let mut k := i
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => k ∈ cars ∧ x i ≤ x k do
    let l ← chooseFrom {l | l.IsLeaderOf k cars x}
    k := l
  return k
where finally
  | spec => all_goals simp_all [SetM.run]; all_goals grind

/-- In a safe lane every car is safely behind all its successive leaders (FM11, Section 6.2). -/
theorem laneSafe_star (cars : Finset Car) (b B : ℝ) (hb : 0 < b) (hbB : b ≤ B)
    (x v : Car → ℝ) (hsafe : LaneSafe cars b B x v) :
    ∀ i ∈ cars, i.IsBehindLStar cars b B x v := by
  intro i hi k hk
  have hpath := (leaders'.spec cars x i).le_wp hi k hk
  exact laneSafe_pairwise cars b B hb hbB x v hsafe i hi k hpath.1 hpath.2


theorem safe_ahead (cars : Finset Car) (A b B ε : ℝ) (hb : 0 < b) (hbB : b ≤ B)
    (x v : Car → ℝ) (hsafe : LaneSafe cars b B x v) (f k l : Car)
    (hk : k.IsLeaderOf f cars x) (hl : l ∈ cars) (hfl : x f < x l)
    (hguard : Safe_ε A b B ε x v f k) : Safe_ε A b B ε x v f l := by
  have hkl : x k ≤ x l := by grind
  have hbehind := laneSafe_pairwise cars b B hb hbB x v hsafe k hk.2.1 l hl hkl
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg (v k))
    (show 0 < 2 * b by positivity) (show 2 * b ≤ 2 * B by linarith)
  by_cases heq : k = l
  · simpa [heq] using hguard
  · have hstop := (hbehind.2 heq).2.1
    dsimp [Safe_ε] at *
    linarith

@[reducible] def CarChoice (A b B ε : ℝ) (cars : Finset Car) (i : Car)
    (x v : Car → ℝ) (ai : ℝ) : Prop :=
  (-B ≤ ai ∧ ai ≤ -b) ∨
  (∃ l ∈ cars, l.IsLeaderOf i cars x ∧ Safe_ε A b B ε x v i l ∧ -B ≤ ai ∧ ai ≤ A) ∨
  (v i = 0 ∧ ai = 0)

theorem carChoice_bounds (A b B ε : ℝ) (cars : Finset Car) (i : Car)
    (x v : Car → ℝ) (ai : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (hchoice : CarChoice A b B ε cars i x v ai) : -B ≤ ai ∧ ai ≤ A := by
  grind

theorem carChoice_follower (A b B ε : ℝ) (cars : Finset Car) (f l : Car)
    (x v : Car → ℝ) (af : ℝ) (hb : 0 < b) (hbB : b ≤ B)
    (hsafe : LaneSafe cars b B x v) (hl : l ∈ cars) (hfl : x f < x l)
    (hchoice : CarChoice A b B ε cars f x v af) : FollowerChoice A b B ε f l x v af := by
  rcases hchoice with hbrake | ⟨k, hk, hleader, hguard, hbounds⟩ | hstop
  · exact Or.inl hbrake
  · exact Or.inr (Or.inl
      ⟨safe_ahead cars A b B ε hb hbB x v hsafe f k l hleader hl hfl hguard, hbounds⟩)
  · exact Or.inr (Or.inr hstop)

theorem laneSafe_subset (cars D : Finset Car) (hsub : D ⊆ cars) (b B : ℝ)
    (hb : 0 < b) (hbB : b ≤ B) (x v : Car → ℝ) (hsafe : LaneSafe cars b B x v) :
    LaneSafe D b B x v := by
  apply And.intro (fun i hi => hsafe.1 i (hsub hi))
  apply And.intro
  · exact fun i hi j hj hneq => hsafe.2.1 i (hsub hi) j (hsub hj) hneq
  · intro i hi j hj hleader
    exact laneSafe_pairwise cars b B hb hbB x v hsafe i (hsub hi) j (hsub hj)
      hleader.2.2.1.le

theorem laneSafe_insert (cars : Finset Car) (n : Car) (b B : ℝ)
    (hb : 0 < b) (hbB : b ≤ B) (x v : Car → ℝ) (hsafe : LaneSafe cars b B x v)
    (hv : 0 ≤ v n) (hx : ∀ j ∈ cars, x n ≠ x j)
    (hfollow : n.IsAheadItsFollower (insert n cars) b B x v)
    (hlead : n.IsBehindItsLeader (insert n cars) b B x v) : LaneSafe (insert n cars) b B x v := by
  have hpairs := laneSafe_pairwise cars b B hb hbB x v hsafe
  apply And.intro
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hv
    · exact hsafe.1 i hi
  apply And.intro
  · intro i hi j hj hneq
    simp only [Finset.mem_insert] at hi hj
    grind
  · intro i hi j hj hleader
    by_cases hin : i = n
    · subst i
      exact hlead j hj hleader
    by_cases hjn : j = n
    · subst j
      exact hfollow i hi hleader
    exact hpairs i (Finset.mem_of_mem_insert_of_ne hi hin)
      j (Finset.mem_of_mem_insert_of_ne hj hjn) hleader.2.2.1.le

def delete' (cars : Finset Car) (b B : ℝ) (x v : Car → ℝ) : SetM (Finset Car)
    requires (0 < b ∧ b ≤ B) ∧ LaneSafe cars b B x v
    ensures D => LaneSafe D b B x v
    := do
  let n ← chooseFrom {n | n ∈ cars}
  return cars.erase n
where finally
  | spec =>
    rename_i hpre hn i hi l hl hleader hne
    have hD := laneSafe_subset cars (cars.erase n) (Finset.erase_subset _ _) b B hpre.1.1 hpre.1.2
      x v hpre.2
    exact ((hD.2.2 i hi l hl hleader).2 hne).2.1

def new' (cars : Finset Car) : SetM (Car × Finset Car)
    requires True
    ensures (n, D) => n ∉ cars ∧ D = insert n cars
    := do
  let n ← chooseFrom {n | n ∉ cars}
  return (n, insert n cars)
where finally
  | spec => exact ‹_ ∈ SetM.run _›

def create' (cars : Finset Car) (b B : ℝ) (x v : Car → ℝ) : SetM (Finset Car)
    requires (0 < b ∧ b ≤ B) ∧ LaneSafe cars b B x v
    ensures D => LaneSafe D b B x v
    := do
  let (n, cars_new) ← new' cars
  unless (0 ≤ v n ∧ ∀ j ∈ cars, x n ≠ x j) do abort
  unless n.IsAheadItsFollower cars_new b B x v do abort
  unless n.IsBehindItsLeader cars_new b B x v do abort
  return cars_new

def delete_l' (lanes : Finset Lane) (cars : Lane → Finset Car)
    (b B : ℝ) (x v : Car → ℝ) : SetM (Lane → Finset Car)
    requires (0 < b ∧ b ≤ B) ∧ ∀ l ∈ lanes, LaneSafe (cars l) b B x v
    ensures D => ∀ l ∈ lanes, LaneSafe (D l) b B x v
    := do
  let mut cars := cars
  for l in lanes.toList
      invariant _pref _suff =>
        (0 < b ∧ b ≤ B) ∧ ∀ l ∈ lanes, LaneSafe (cars l) b B x v do
    let j ← choose ℕ
    for _ in [:j]
        invariant _pref _suff =>
          (0 < b ∧ b ≤ B) ∧ ∀ l ∈ lanes, LaneSafe (cars l) b B x v do
      let laneCars ← delete' (cars l) b B x v
      cars := Function.update cars l laneCars
  return cars
where finally
  | spec =>
    all_goals
      have hl : l ∈ lanes := by
        have h := ‹ForIn.toList lanes.toList = _›
        simp only [Std.Internal.ForIn.toList_list] at h
        rw [← Finset.mem_toList, h]
        simp
      grind

def create_l' (lanes : Finset Lane) (cars : Lane → Finset Car)
    (b B : ℝ) (x v : Car → ℝ) : SetM (Lane → Finset Car)
    requires (0 < b ∧ b ≤ B) ∧ ∀ l ∈ lanes, LaneSafe (cars l) b B x v
    ensures D => ∀ l ∈ lanes, LaneSafe (D l) b B x v
    := do
  let mut cars := cars
  for l in lanes.toList
      invariant _pref _suff =>
        (0 < b ∧ b ≤ B) ∧ ∀ l ∈ lanes, LaneSafe (cars l) b B x v do
    let j ← choose ℕ
    for _ in [:j]
        invariant _pref _suff =>
          (0 < b ∧ b ≤ B) ∧ ∀ l ∈ lanes, LaneSafe (cars l) b B x v do
      let laneCars ← create' (cars l) b B x v
      cars := Function.update cars l laneCars
  return cars
where finally
  | spec =>
    all_goals
      have hl : l ∈ lanes := by
        have h := ‹ForIn.toList lanes.toList = _›
        simp only [Std.Internal.ForIn.toList_list] at h
        rw [← Finset.mem_toList, h]
        simp
      grind

end FM11
