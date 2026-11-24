import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import CPSLib.Core.Semantics

/-!
# Event Region and Controller Totality Tactics

Provides:
- `event_closed`: proves `IsClosed {s | P s}` for predicates built from `≤`, `≥`, `=`, `∧`,
  `∨`, `∀`, `→`, `True`, `False`, and `closure`, using `fun_prop` for continuity.
- `event_outside_covers`: proves `∀ st, st ∈ closure {s | ¬ H s} → O st`, either directly
  (when `O` is `closedComplement H`) or via `closure_minimal` plus `event_closed`.
- `controller_total`: proves `bounds → ∀ st, domain st → (SetM.run (run st)).Nonempty`
  compositionally over imperative `SetM` controllers (`pure`, `choose`, `chooseFrom`, `<|>`,
  `ensure`, `if`, and `do`/`>>=`).
-/

namespace CPSLib.EventRegionTactic

theorem isClosed_and {S : Type*} [TopologicalSpace S] {P Q : S → Prop}
    (hP : IsClosed {s | P s}) (hQ : IsClosed {s | Q s}) :
    IsClosed {s | P s ∧ Q s} :=
  hP.inter hQ

theorem isClosed_or {S : Type*} [TopologicalSpace S] {P Q : S → Prop}
    (hP : IsClosed {s | P s}) (hQ : IsClosed {s | Q s}) :
    IsClosed {s | P s ∨ Q s} :=
  hP.union hQ

theorem isClosed_forall {S : Type*} {ι : Sort*} [TopologicalSpace S] {P : ι → S → Prop}
    (hP : ∀ i, IsClosed {s | P i s}) :
    IsClosed {s | ∀ i, P i s} := by
  have heq : {s | ∀ i, P i s} = ⋂ i, {s | P i s} := by
    ext s
    simp
  rw [heq]
  exact isClosed_iInter hP

theorem isClosed_ge {S α : Type*} [TopologicalSpace S] [TopologicalSpace α]
    [Preorder α] [OrderClosedTopology α] {f g : S → α}
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed {s | f s ≥ g s} :=
  isClosed_le hg hf

theorem isClosed_true {S : Type*} [TopologicalSpace S] :
    IsClosed {_s : S | True} :=
  isClosed_univ

theorem isClosed_false {S : Type*} [TopologicalSpace S] :
    IsClosed {_s : S | False} :=
  isClosed_empty

theorem covers_of_subset_of_isClosed {S : Type*} [TopologicalSpace S] {H O : S → Prop}
    (hSub : ∀ s, ¬ H s → O s) (hClosed : IsClosed {s | O s}) :
    ∀ st, st ∈ closure {s | ¬ H s} → O st :=
  fun _ hst ↦ closure_minimal hSub hClosed hst

/-- Prove `IsClosed {s | P s}` for closed algebraic/logical event regions. -/
macro "event_closed" : tactic =>
  `(tactic| (
    try dsimp only
    repeat' first
      | exact CPSLib.EventRegionTactic.isClosed_true
      | exact CPSLib.EventRegionTactic.isClosed_false
      | exact isClosed_closure
      | apply CPSLib.EventRegionTactic.isClosed_and
      | apply CPSLib.EventRegionTactic.isClosed_or
      | (apply CPSLib.EventRegionTactic.isClosed_forall; intro _)
      | (apply isClosed_le <;> fun_prop)
      | (apply CPSLib.EventRegionTactic.isClosed_ge <;> fun_prop)
      | (apply isClosed_eq <;> fun_prop)
  ))

/-- Prove `∀ st, st ∈ closure {s | ¬ H s} → O st`, either by identity (when `O` is the
closed complement) or by showing `¬ H s → O s` and `IsClosed {s | O s}`. -/
macro "event_outside_covers" : tactic =>
  `(tactic| (
    first
      | (intro _ h; exact h)
      | (apply CPSLib.EventRegionTactic.covers_of_subset_of_isClosed
         · intro s hs
           try dsimp only at hs ⊢
           push Not at hs
           first
             | grind
             | linarith
         · event_closed)
  ))

/-! ### Controller totality lemmas and tactic -/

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

open Lean Meta Elab Tactic in
/-- Unfold a user-defined controller `def` at the head of `(SetM.run prog).Nonempty`. -/
elab "unfold_setm_head" : tactic => do
  let goal ← getMainGoal
  let target ← goal.getType
  if target.isAppOfArity ``Set.Nonempty 2 then
    let arg := target.appArg!
    if arg.isAppOfArity ``SetM.run 2 then
      let prog := arg.appArg!
      let fn := prog.getAppFn
      let primitives : List Name :=
        [``Pure.pure, ``Bind.bind, ``OrElse.orElse, ``CPSLib.choose,
         ``CPSLib.chooseFrom, ``CPSLib.ensure, ``CPSLib.abort, ``ite, ``dite]
      if let .const declName _ := fn then
        if declName ∉ primitives then
          if let some prog' ← unfoldDefinition? prog then
            let newArg := mkApp arg.appFn! prog'
            let newTarget := mkApp target.appFn! newArg
            let newGoal ← goal.replaceTargetDefEq newTarget
            replaceMainGoal [newGoal]

/-- Recursively decompose `(SetM.run prog).Nonempty` for imperative `SetM` programs. -/
syntax "setm_nonempty" : tactic

macro_rules
  | `(tactic| setm_nonempty) =>
    `(tactic| (
      unfold_setm_head
      try simp only [bind_assoc, pure_bind, bind_pure]
      first
        | exact CPSLib.EventRegionTactic.nonempty_pure _
        | exact CPSLib.EventRegionTactic.nonempty_choose
        | (apply CPSLib.EventRegionTactic.nonempty_bind_orElse_left; setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_bind_orElse_right; setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_bind_choose; setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_bind_ensure
           · first | assumption | linarith | grind
           · setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_bind_Icc_left
           · linarith
           · setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_bind_Icc_right
           · linarith
           · setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_bind_norm_le
           · linarith
           · setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_orElse_left; setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_orElse_right; setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_ensure; first | assumption | linarith | grind)
        | (apply CPSLib.EventRegionTactic.nonempty_chooseFrom_Icc; linarith)
        | (apply CPSLib.EventRegionTactic.nonempty_chooseFrom_norm_le; linarith)
        | (apply CPSLib.EventRegionTactic.nonempty_chooseFrom_const_fun;
            try dsimp only; first | exact ⟨rfl, rfl⟩ | rfl | simp_all)
        | (split_ifs <;> setm_nonempty)
    ))

/-- Prove `bounds → ∀ st, domain st → (SetM.run (run st)).Nonempty` for imperative
`Controller` definitions. -/
macro "controller_total" : tactic =>
  `(tactic| (
    try simp only [and_imp]
    intros
    try dsimp only at *
    setm_nonempty
  ))

end CPSLib.EventRegionTactic
