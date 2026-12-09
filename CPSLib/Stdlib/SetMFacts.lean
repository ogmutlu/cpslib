import CPSLib.Core.Semantics
import Mathlib.Analysis.Normed.Group.Basic

/-!
# SetMFacts

Facts about the runs of `SetM` programs, for programs written as imperative `do` blocks: `pure`,
`choose`, `chooseFrom`, `ensure`, `abort`, `<|>`, `>>=`, `if`, and `for` loops over lists and
ranges. `CPSLib.Core.Semantics` characterizes the runs of each construct (`mem_run_bind` and the
others); this file adds the facts that proofs about whole programs apply step by step:

- Normal forms of tests: `unless P do abort` and `if P then p else abort` are `ensure`
  (`ite_else_abort`, `ite_then_abort`), and nothing runs after `abort` (`abort_bind`).
- Some run exists (`nonempty_*`): a controller always has an answer.
- A given value is a run (`mem_*`): an environment can leave the context as it is, a controller
  may give a particular command. `mem_forIn_list_self` and `mem_forIn_update_of` follow loops.
- Every run of one program is a run of another (`subset_*`): one controller refines another.

The tactics of `CPSLib.Tactic.ModelObligations` apply these facts to the proof fields of models.
-/

namespace CPSLib

/-! ## Normal forms of tests -/

theorem abort_bind {α β : Type u} (f : α → SetM β) : (abort : SetM α) >>= f = abort := by
  apply SetM.ext
  intro y
  simp only [mem_run_bind, mem_run_abort, false_and, exists_false]

theorem ite_else_abort {α : Type} (P : Prop) [Decidable P] (p : SetM α) :
    (if P then p else abort) = (ensure P >>= fun _ => p) := by
  apply SetM.ext
  intro y
  by_cases h : P <;> simp [h]

theorem ite_then_abort {α : Type} (P : Prop) [Decidable P] (p : SetM α) :
    (if P then abort else p) = (ensure (¬ P) >>= fun _ => p) := by
  apply SetM.ext
  intro y
  by_cases h : P <;> simp [h]

/-! ## Some run exists -/

theorem nonempty_pure {α : Type*} (a : α) :
    (SetM.run (pure a : SetM α)).Nonempty :=
  ⟨a, Set.mem_singleton a⟩

theorem nonempty_choose {α : Type*} [Nonempty α] :
    (SetM.run (choose α)).Nonempty :=
  Set.univ_nonempty

theorem nonempty_ensure {P : Prop} (h : P) :
    (SetM.run (ensure P)).Nonempty :=
  ⟨(), h⟩

theorem nonempty_orElse_left {α : Type*} {p q : SetM α}
    (hp : (SetM.run p).Nonempty) :
    (SetM.run (p <|> q)).Nonempty :=
  hp.mono Set.subset_union_left

theorem nonempty_orElse_right {α : Type*} {p q : SetM α}
    (hq : (SetM.run q).Nonempty) :
    (SetM.run (p <|> q)).Nonempty :=
  hq.mono Set.subset_union_right

theorem nonempty_bind_exists {α β : Type u} {p : SetM α} {f : α → SetM β}
    (h : ∃ a ∈ SetM.run p, (SetM.run (f a)).Nonempty) :
    (SetM.run (p >>= f)).Nonempty := by
  obtain ⟨a, ha, b, hb⟩ := h
  refine ⟨b, ?_⟩
  change b ∈ ⋃ a' ∈ SetM.run p, SetM.run (f a')
  exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, hb⟩⟩

theorem nonempty_bind_orElse_left {α β : Type u} {p q : SetM α} {f : α → SetM β}
    (h : (SetM.run (p >>= f)).Nonempty) :
    (SetM.run ((p <|> q) >>= f)).Nonempty := by
  obtain ⟨b, hb⟩ := h
  change b ∈ ⋃ a ∈ SetM.run p, SetM.run (f a) at hb
  simp only [Set.mem_iUnion] at hb
  obtain ⟨a, ha, hfa⟩ := hb
  exact nonempty_bind_exists ⟨a, Set.mem_union_left _ ha, b, hfa⟩

theorem nonempty_bind_orElse_right {α β : Type u} {p q : SetM α} {f : α → SetM β}
    (h : (SetM.run (q >>= f)).Nonempty) :
    (SetM.run ((p <|> q) >>= f)).Nonempty := by
  obtain ⟨b, hb⟩ := h
  change b ∈ ⋃ a ∈ SetM.run q, SetM.run (f a) at hb
  simp only [Set.mem_iUnion] at hb
  obtain ⟨a, ha, hfa⟩ := hb
  exact nonempty_bind_exists ⟨a, Set.mem_union_right _ ha, b, hfa⟩

theorem nonempty_bind_choose {α β : Type u} [Inhabited α] {f : α → SetM β}
    (h : (SetM.run (f default)).Nonempty) :
    (SetM.run (choose α >>= f)).Nonempty :=
  nonempty_bind_exists ⟨default, trivial, h⟩

theorem nonempty_bind_ensure {β : Type} {P : Prop} {f : Unit → SetM β}
    (hP : P) (hf : (SetM.run (f ())).Nonempty) :
    (SetM.run (ensure P >>= f)).Nonempty :=
  nonempty_bind_exists ⟨(), hP, hf⟩

theorem nonempty_bind_choose_ensure_Icc_left {β : Type} {lo hi : ℝ} {f : ℝ → SetM β}
    (hle : lo ≤ hi) (hf : (SetM.run (f lo)).Nonempty) :
    (SetM.run (choose ℝ >>= fun x => ensure (lo ≤ x ∧ x ≤ hi) >>= fun _ => f x)).Nonempty :=
  nonempty_bind_exists ⟨lo, trivial, nonempty_bind_ensure ⟨le_rfl, hle⟩ hf⟩

theorem nonempty_bind_choose_ensure_Icc_right {β : Type} {lo hi : ℝ} {f : ℝ → SetM β}
    (hle : lo ≤ hi) (hf : (SetM.run (f hi)).Nonempty) :
    (SetM.run (choose ℝ >>= fun x => ensure (lo ≤ x ∧ x ≤ hi) >>= fun _ => f x)).Nonempty :=
  nonempty_bind_exists ⟨hi, trivial, nonempty_bind_ensure ⟨hle, le_rfl⟩ hf⟩

theorem nonempty_forIn_list {α β : Type} (xs : List α) (init : β)
    {step : α → β → SetM (ForInStep β)}
    (h : ∀ x ∈ xs, ∀ b, (SetM.run (step x b)).Nonempty) :
    (SetM.run (ForIn.forIn xs init step)).Nonempty := by
  induction xs generalizing init with
  | nil => exact ⟨init, Set.mem_singleton init⟩
  | cons x xs ih =>
    obtain ⟨s, hs⟩ := h x List.mem_cons_self init
    cases s with
    | done b =>
      refine ⟨b, ?_⟩
      simp only [List.forIn_cons, mem_run_bind]
      exact ⟨ForInStep.done b, hs, Set.mem_singleton b⟩
    | yield b =>
      obtain ⟨b', hb'⟩ := ih b (fun y hy => h y (List.mem_cons_of_mem x hy))
      refine ⟨b', ?_⟩
      simp only [List.forIn_cons, mem_run_bind]
      exact ⟨ForInStep.yield b, hs, hb'⟩

theorem nonempty_bind_forIn_list {α β γ : Type} (xs : List α) (init : β)
    {step : α → β → SetM (ForInStep β)} {cont : β → SetM γ}
    (hStep : ∀ x ∈ xs, ∀ b, (SetM.run (step x b)).Nonempty)
    (hCont : ∀ b, (SetM.run (cont b)).Nonempty) :
    (SetM.run (ForIn.forIn xs init step >>= cont)).Nonempty := by
  obtain ⟨b, hb⟩ := nonempty_forIn_list xs init hStep
  exact nonempty_bind_exists ⟨b, hb, hCont b⟩

theorem nonempty_forIn_range {β : Type} (n : ℕ) (init : β)
    {step : ℕ → β → SetM (ForInStep β)}
    (h : ∀ i < n, ∀ b, (SetM.run (step i b)).Nonempty) :
    (SetM.run (ForIn.forIn [:n] init step)).Nonempty := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply nonempty_forIn_list
  intro i hi b
  have hLt : i < n := by
    simp only [List.mem_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
      Nat.div_one] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    omega
  exact h i hLt b

theorem nonempty_bind_forIn_range {β γ : Type} (n : ℕ) (init : β)
    {step : ℕ → β → SetM (ForInStep β)} {cont : β → SetM γ}
    (hStep : ∀ i < n, ∀ b, (SetM.run (step i b)).Nonempty)
    (hCont : ∀ b, (SetM.run (cont b)).Nonempty) :
    (SetM.run (ForIn.forIn [:n] init step >>= cont)).Nonempty := by
  obtain ⟨b, hb⟩ := nonempty_forIn_range n init hStep
  exact nonempty_bind_exists ⟨b, hb, hCont b⟩

theorem nonempty_bind_Icc_left {β : Type} {lo hi : ℝ} {f : ℝ → SetM β}
    (hle : lo ≤ hi) (hf : (SetM.run (f lo)).Nonempty) :
    (SetM.run (chooseFrom {x : ℝ | lo ≤ x ∧ x ≤ hi} >>= f)).Nonempty :=
  nonempty_bind_exists ⟨lo, ⟨le_rfl, hle⟩, hf⟩

theorem nonempty_bind_Icc_right {β : Type} {lo hi : ℝ} {f : ℝ → SetM β}
    (hle : lo ≤ hi) (hf : (SetM.run (f hi)).Nonempty) :
    (SetM.run (chooseFrom {x : ℝ | lo ≤ x ∧ x ≤ hi} >>= f)).Nonempty :=
  nonempty_bind_exists ⟨hi, ⟨hle, le_rfl⟩, hf⟩

theorem nonempty_bind_norm_le {V β : Type} [SeminormedAddCommGroup V] {r : ℝ}
    {f : V → SetM β} (hr : 0 ≤ r) (hf : (SetM.run (f 0)).Nonempty) :
    (SetM.run (chooseFrom {v : V | ‖v‖ ≤ r} >>= f)).Nonempty :=
  nonempty_bind_exists ⟨0, by change ‖(0 : V)‖ ≤ r; simpa using hr, hf⟩

theorem nonempty_chooseFrom_Icc {lo hi : ℝ} (hle : lo ≤ hi) :
    (SetM.run (chooseFrom {x : ℝ | lo ≤ x ∧ x ≤ hi})).Nonempty :=
  ⟨lo, le_rfl, hle⟩

theorem nonempty_chooseFrom_norm_le {V : Type} [SeminormedAddCommGroup V] {r : ℝ} (hr : 0 ≤ r) :
    (SetM.run (chooseFrom {v : V | ‖v‖ ≤ r})).Nonempty :=
  ⟨0, by change ‖(0 : V)‖ ≤ r; simpa using hr⟩

theorem nonempty_chooseFrom_const_fun {I α : Type*} {c : α} {P : (I → α) → Prop}
    (h : P (fun _ ↦ c)) :
    (SetM.run (chooseFrom {f : I → α | P f})).Nonempty :=
  ⟨fun _ ↦ c, h⟩

/-! A chosen value that later tests constrain is left open as a witness, and the test that
determines it fixes it. -/

theorem nonempty_bind_choose_of {α β : Type u} {f : α → SetM β} {a : α}
    (h : (SetM.run (f a)).Nonempty) : (SetM.run (choose α >>= f)).Nonempty :=
  nonempty_bind_exists ⟨a, trivial, h⟩

theorem nonempty_chooseFrom_of {α : Type u} {S : Set α} {a : α} (h : a ∈ S) :
    (SetM.run (chooseFrom S)).Nonempty :=
  ⟨a, h⟩

theorem nonempty_bind_chooseFrom_of {α β : Type u} {S : Set α} {f : α → SetM β} {a : α}
    (ha : a ∈ S) (h : (SetM.run (f a)).Nonempty) : (SetM.run (chooseFrom S >>= f)).Nonempty :=
  nonempty_bind_exists ⟨a, ha, h⟩

/-! ## A given value is a run -/

theorem mem_pure_of {α : Type u} {x a : α} (h : x = a) : x ∈ SetM.run (pure a : SetM α) :=
  h ▸ Set.mem_singleton x

/-- `mem_run_bind_of` with the hypotheses in the other order: first the run of `f` that ends in
`y`, which often determines the intermediate result `x`. -/
theorem mem_run_bind_of_result {α β : Type u} {p : SetM α} {f : α → SetM β} {x : α} {y : β}
    (hy : y ∈ SetM.run (f x)) (hx : x ∈ SetM.run p) : y ∈ SetM.run (p >>= f) :=
  mem_run_bind_of hx hy

theorem mem_choose {α : Type u} {x : α} : x ∈ SetM.run (choose α) :=
  trivial

theorem mem_chooseFrom_of {α : Type u} {S : Set α} {x : α} (h : x ∈ S) :
    x ∈ SetM.run (chooseFrom S) :=
  h

theorem mem_ensure_of {P : Prop} {u : Unit} (h : P) : u ∈ SetM.run (ensure P) :=
  h

theorem mem_orElse_left {α : Type u} {p q : SetM α} {x : α} (h : x ∈ SetM.run p) :
    x ∈ SetM.run (p <|> q) :=
  Or.inl h

theorem mem_orElse_right {α : Type u} {p q : SetM α} {x : α} (h : x ∈ SetM.run q) :
    x ∈ SetM.run (p <|> q) :=
  Or.inr h

/-- A loop may leave its state as it is when every iteration may. -/
theorem mem_forIn_list_self {α β : Type} (xs : List α) (init : β)
    {step : α → β → SetM (ForInStep β)}
    (h : ∀ x ∈ xs, ForInStep.yield init ∈ SetM.run (step x init)) :
    init ∈ SetM.run (ForIn.forIn xs init step) := by
  induction xs with
  | nil => exact Set.mem_singleton init
  | cons x xs ih =>
    simp only [List.forIn_cons, mem_run_bind]
    exact ⟨_, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)⟩

theorem mem_forIn_range_self {β : Type} (n : ℕ) (init : β)
    {step : ℕ → β → SetM (ForInStep β)}
    (h : ∀ i < n, ForInStep.yield init ∈ SetM.run (step i init)) :
    init ∈ SetM.run (ForIn.forIn [:n] init step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply mem_forIn_list_self
  intro i hi
  have hLt : i < n := by
    simp only [List.mem_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
      Nat.div_one] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    omega
  exact h i hLt

/-- A loop that runs zero times leaves its state as it is: a repetition `let n ← choose ℕ;
for _ in [:n] do …` can always be skipped. -/
theorem mem_forIn_range_zero {β : Type} (init : β) {step : ℕ → β → SetM (ForInStep β)} :
    init ∈ SetM.run (ForIn.forIn [:0] init step) :=
  mem_forIn_range_self 0 init fun _ h => absurd h (Nat.not_lt_zero _)

theorem mem_run_ite {α : Type} {c : Prop} [Decidable c] {p q : SetM α} {x : α} :
    x ∈ SetM.run (if c then p else q) ↔ (c ∧ x ∈ SetM.run p) ∨ (¬ c ∧ x ∈ SetM.run q) := by
  split_ifs with h <;> simp [h]

/-- A loop that gives every listed index a value of its own may give the indices the values of
`a`: when every step may give its index the value of `a`, and every index not listed has the
initial value. -/
theorem mem_forIn_update_of {α β : Type} [DecidableEq α] (xs : List α) (hNodup : xs.Nodup)
    (init a : α → β) {body : α → (α → β) → SetM (ForInStep (α → β))}
    (hStep : ∀ i ∈ xs, ∀ r, ForInStep.yield (Function.update r i (a i)) ∈ SetM.run (body i r))
    (hFrame : ∀ i, i ∉ xs → a i = init i) :
    a ∈ SetM.run (ForIn.forIn xs init body) := by
  induction xs generalizing init with
  | nil => exact funext (fun i => hFrame i List.not_mem_nil) ▸ rfl
  | cons i xs ih =>
    obtain ⟨hi, hNodup⟩ := List.nodup_cons.mp hNodup
    rw [List.forIn_cons]
    refine mem_run_bind_of (hStep i List.mem_cons_self init) ?_
    refine ih hNodup _ (fun j hj r => hStep j (List.mem_cons_of_mem _ hj) r) fun j hj => ?_
    by_cases hji : j = i
    · subst hji
      simp
    · rw [Function.update_of_ne hji]
      exact hFrame j (by simp [hji, hj])

/-! ## Every run of one program is a run of another -/

theorem subset_abort {α : Type*} {q : SetM α} :
    SetM.run abort ⊆ SetM.run q :=
  Set.empty_subset _

theorem subset_ensure {P Q : Prop} (h : P → Q) :
    SetM.run (ensure P) ⊆ SetM.run (ensure Q) :=
  fun _ hp => h hp

theorem subset_chooseFrom {α : Type*} {S₁ S₂ : Set α} (h : ∀ x, x ∈ S₁ → x ∈ S₂) :
    SetM.run (chooseFrom S₁) ⊆ SetM.run (chooseFrom S₂) :=
  h

theorem subset_orElse {α : Type*} {p₁ p₂ q₁ q₂ : SetM α}
    (hp : SetM.run p₁ ⊆ SetM.run p₂) (hq : SetM.run q₁ ⊆ SetM.run q₂) :
    SetM.run (p₁ <|> q₁) ⊆ SetM.run (p₂ <|> q₂) :=
  Set.union_subset_union hp hq

theorem subset_orElse_left {α : Type*} {p q₁ q₂ : SetM α}
    (h : SetM.run p ⊆ SetM.run q₁) :
    SetM.run p ⊆ SetM.run (q₁ <|> q₂) :=
  h.trans Set.subset_union_left

theorem subset_orElse_right {α : Type*} {p q₁ q₂ : SetM α}
    (h : SetM.run p ⊆ SetM.run q₂) :
    SetM.run p ⊆ SetM.run (q₁ <|> q₂) :=
  h.trans Set.subset_union_right

theorem subset_bind {α β : Type u} {p₁ p₂ : SetM α} {f₁ f₂ : α → SetM β}
    (hp : SetM.run p₁ ⊆ SetM.run p₂)
    (hf : ∀ a ∈ SetM.run p₁, SetM.run (f₁ a) ⊆ SetM.run (f₂ a)) :
    SetM.run (p₁ >>= f₁) ⊆ SetM.run (p₂ >>= f₂) := by
  intro b hb
  change b ∈ ⋃ a ∈ SetM.run p₁, SetM.run (f₁ a) at hb
  change b ∈ ⋃ a ∈ SetM.run p₂, SetM.run (f₂ a)
  simp only [Set.mem_iUnion] at hb ⊢
  obtain ⟨a, ha, hfa⟩ := hb
  exact ⟨a, hp ha, hf a ha hfa⟩

theorem subset_bind_ensure_left {β : Type} {P : Prop} {f : Unit → SetM β} {q : SetM β}
    (h : P → SetM.run (f ()) ⊆ SetM.run q) :
    SetM.run (ensure P >>= f) ⊆ SetM.run q := by
  intro b hb
  change b ∈ ⋃ _x ∈ {x : Unit | P}, SetM.run (f ()) at hb
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hb
  obtain ⟨_, hP, hfb⟩ := hb
  exact h hP hfb

theorem subset_bind_ensure_right {β : Type} {P : Prop} {p : SetM β} {f : Unit → SetM β}
    (hP : P) (h : SetM.run p ⊆ SetM.run (f ())) :
    SetM.run p ⊆ SetM.run (ensure P >>= f) := by
  intro b hb
  change b ∈ ⋃ _x ∈ {x : Unit | P}, SetM.run (f ())
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨(), hP, h hb⟩

end CPSLib
