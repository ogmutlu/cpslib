import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import CPSLib.Core.Semantics

/-!
# Event Region, Controller Totality, and Controller Refinement Tactics

Provides:
- `event_closed`: proves `IsClosed {s | P s}` for predicates built from `≤`, `≥`, `=`, `∧`,
  `∨`, `∀`, `→`, `True`, `False`, and `closure`, using `fun_prop` for continuity.
- `covers_whole`: proves `∀ k s, domain k s → event k s ∨ outside k s`, either directly (when
  `outside` is the closed complement of `event`) or by showing `outside k s` where `event k s`
  fails.
- `indexed_closed`: proves `∀ i k, IsClosed {s | regions i k s ∧ domain k s}` for all regions at
  once, or region by region for regions defined by cases on the index.
- `event_regions_closed`, `event_covers_whole`: the same two obligations for the `Bool`-indexed
  regions of an `EventModel`, reduced to the event region and the region beyond it.
- `controller_total`: proves `bounds → ∀ st, domain st → (SetM.run (run st)).Nonempty`
  compositionally over imperative `SetM` controllers (`pure`, `choose`, `chooseFrom`, `<|>`,
  `ensure`, `if`, and `do`/`>>=`).
- `controller_refines`: proves `∀ st, domain st → inv st → SetM.run (c₁ st) ⊆ SetM.run (c₂ st)`
  compositionally over imperative `SetM` controllers.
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

theorem isClosed_ite {K S : Type*} [TopologicalSpace S] {E O d : K → S → Prop}
    (hE : ∀ k, IsClosed {s | E k s ∧ d k s}) (hO : ∀ k, IsClosed {s | O k s ∧ d k s}) :
    ∀ b : Bool, ∀ k, IsClosed {s | (if b then E else O) k s ∧ d k s}
  | true => hE
  | false => hO

theorem covers_ite {K S : Type*} {E O d : K → S → Prop}
    (h : ∀ k s, d k s → E k s ∨ O k s) : ∀ k s, d k s → ∃ b : Bool, (if b then E else O) k s :=
  fun k s hs => (h k s hs).elim (⟨true, ·⟩) (⟨false, ·⟩)

open Lean Elab Tactic Meta in
/-- Unfold the project's predicates and plants in the goal, so that `event_closed` sees what they
are defined as: every definition from a `CPSLib` module or the current file whose result is a
proposition (e.g. an event region `llcEventRegion B f l`) or a plant (e.g. `llcPlant f l` in
`(llcPlant f l).domain k s`). Library definitions such as `IsClosed` are left alone. Fails if
there is nothing to unfold. -/
elab "unfold_model_defs" : tactic => do
  let env ← getEnv
  let target ← instantiateMVars (← getMainTarget)
  let mut names : Array Name := #[]
  for n in target.getUsedConstants do
    let some (.defnInfo d) := env.find? n | continue
    if (← isProjectionFn n) then continue
    let ours := match ← findModuleOf? n with
      | none => true
      | some m => (`CPSLib).isPrefixOf m
    unless ours do continue
    let body := d.type.getForallBody
    if body.isProp || body.isAppOf `CPSLib.Plant then names := names.push n
  if names.isEmpty then throwError "unfold_model_defs: no predicate or plant to unfold"
  for n in names do
    try evalTactic (← `(tactic| simp only [$(mkIdent n):ident])) catch _ => pure ()

/-- Prove `IsClosed {s | P s}` for closed algebraic/logical event regions. The project's predicates
and plants are unfolded first, so the default closedness proofs of `SwitchedModel` and
`EventModel` work for named event regions and concrete plants. -/
macro "event_closed" : tactic =>
  `(tactic| (
    try unfold_model_defs
    try dsimp only
    repeat' first
      | exact CPSLib.EventRegionTactic.isClosed_true
      | exact CPSLib.EventRegionTactic.isClosed_false
      | exact isClosed_closure
      | with_reducible apply CPSLib.EventRegionTactic.isClosed_and
      | with_reducible apply CPSLib.EventRegionTactic.isClosed_or
      | (with_reducible apply CPSLib.EventRegionTactic.isClosed_forall; intro _)
      | (apply isClosed_le <;> fun_prop)
      | (apply CPSLib.EventRegionTactic.isClosed_ge <;> fun_prop)
      | (apply isClosed_eq <;> fun_prop)
  ))

/-- Prove `∀ k, IsClosed {s | P k s}` for the regions of every mode: by `event_closed` for all modes
at once, or else mode by mode for regions defined by cases on the mode. -/
macro "regions_closed" : tactic =>
  `(tactic| first
    | (intro _; event_closed; done)
    | (intro k; cases k <;> (event_closed; done)))

/-- Prove `∀ k s, domain k s → event k s ∨ outside k s`: directly when `outside` is the closed
complement of `event`, or else by showing `outside k s` from `¬ event k s` and the domain. -/
macro "covers_whole" : tactic =>
  `(tactic| (
    intro _ s hs
    first
      | exact (em _).imp_right fun h => subset_closure h
      | (refine (em _).imp_right fun h => ?_
         revert hs h
         try unfold_model_defs
         intro hs h
         try dsimp only at h hs ⊢
         try push Not at h
         all_goals first
           | grind
           | linarith)))

/-- Prove `∀ i k, IsClosed {s | regions i k s ∧ domain k s}`: for all regions at once, or else
region by region for regions defined by cases on the index. -/
macro "indexed_closed" : tactic =>
  `(tactic| first
    | (intro _; regions_closed; done)
    | (intro i; cases i <;> (regions_closed; done)))

/-- `regions_closed` for the regions `if b then event else outside` of an `EventModel`. -/
macro "event_regions_closed" : tactic =>
  `(tactic| (apply CPSLib.EventRegionTactic.isClosed_ite <;> regions_closed))

/-- `covers_whole` for the regions `if b then event else outside` of an `EventModel`. -/
macro "event_covers_whole" : tactic =>
  `(tactic| (apply CPSLib.EventRegionTactic.covers_ite; covers_whole))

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

open Lean Meta Elab Tactic in
/-- Reduce the leading `bounds` hypothesis (e.g. `e.bounds`) in `bounds → ...` via `whnf`. -/
elab "whnf_bounds_goal" : tactic => do
  let goal ← getMainGoal
  let target ← goal.getType
  if let .forallE n dom body bi := target then
    if !body.hasLooseBVars then
      let dom' ← whnf dom
      if dom' != dom then
        let newTarget := .forallE n dom' body bi
        let newGoal ← goal.replaceTargetDefEq newTarget
        replaceMainGoal [newGoal]

open Lean Meta Elab Tactic in
/-- Repeatedly unfold non-primitive `SetM` head definitions and structure projections
without unfolding `SetM` primitives (`bind`, `pure`, `orElse`, `chooseFrom`, `ensure`, etc.). -/
private partial def reduceSetMHead (prog : Expr) : MetaM (Option Expr) := do
  let primitives : List Name :=
    [``Pure.pure, ``Bind.bind, ``OrElse.orElse, ``HOrElse.hOrElse, ``ForIn.forIn, ``CPSLib.choose,
     ``CPSLib.chooseFrom, ``CPSLib.ensure, ``CPSLib.abort, ``ite, ``dite]
  let rec go (e : Expr) (changed : Bool) : MetaM (Option Expr) := do
    let e := e.consumeMData.headBeta
    let fn := e.getAppFn.consumeMData
    match fn with
    | .proj _ _ _ =>
      if let some fn' ← reduceProj? fn then
        go (mkAppN fn' e.getAppArgs) true
      else
        return if changed then some e else none
    | .const declName _ =>
      if declName ∈ primitives then
        return if changed then some e else none
      -- `S.casesOn` of a structure (a pattern `fun (x, v) => …` or `fun ⟨x, v⟩ => …`): pass
      -- the fields to the continuation as projections.
      let env ← getEnv
      if isCasesOnRecursor env declName then
        if let some info := getStructureInfo? env declName.getPrefix then
          let numParams := (← getConstInfoInduct declName.getPrefix).numParams
          if e.getAppNumArgs == numParams + 3 then
            let scrut := e.getArg! (numParams + 1)
            let cont := e.getArg! (numParams + 2)
            let fields := (List.range info.fieldNames.size).toArray.map fun i =>
              Expr.proj declName.getPrefix i scrut
            return ← go (mkAppN cont fields) true
      match ← reduceMatcher? e with
      | .reduced e' => return ← go e' true
      | _ =>
        if let some mApp ← matchMatcherApp? e then
          if mApp.alts.size == 1 then
            if let some e' ← unfoldDefinition? e then
              return ← go e' true
      if let some projInfo ← getProjectionFnInfo? declName then
        if projInfo.numParams < e.getAppNumArgs then
          let args := e.getAppArgs
          let structVal ← whnf args[projInfo.numParams]!
          if let some val ← project? structVal projInfo.i then
            let rest := args.extract (projInfo.numParams + 1) args.size
            return ← go (mkAppN val rest) true
      if let some e' ← unfoldDefinition? e then
        go e' true
      else
        return if changed then some e else none
    | _ =>
      return if changed then some e else none
  go prog false

open Lean Meta Elab Tactic in
/-- Unfold a user-defined controller `def` at the head of `(SetM.run prog).Nonempty`. -/
elab "unfold_setm_head" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  if target.isAppOfArity ``Set.Nonempty 2 then
    let arg := target.appArg!
    if arg.isAppOfArity ``SetM.run 2 then
      if let some prog' ← reduceSetMHead arg.appArg! then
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
        | (apply CPSLib.EventRegionTactic.nonempty_bind_choose_ensure_Icc_left
           · linarith
           · setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_bind_choose_ensure_Icc_right
           · linarith
           · setm_nonempty)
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
        | (apply CPSLib.EventRegionTactic.nonempty_forIn_list
           intro _ _ _
           setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_bind_forIn_list
           · intro _ _ _; setm_nonempty
           · intro _; setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_forIn_range
           intro _ _ _
           first | omega | setm_nonempty)
        | (apply CPSLib.EventRegionTactic.nonempty_bind_forIn_range
           · intro _ _ _; first | omega | setm_nonempty
           · intro _; setm_nonempty)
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
    whnf_bounds_goal
    try simp only [and_imp]
    intros
    try dsimp only at *
    setm_nonempty
  ))

/-- Prove `bounds → ∀ k st, domain k st → ∃ k' ∈ SetM.run (update k st), domain k' st` for
standard pure discrete updates (such as the default `fun k _ => pure k`). -/
macro "update_total" : tactic =>
  `(tactic| (
    whnf_bounds_goal
    try simp only [and_imp]
    intros
    try dsimp only at *
    first
      | exact ⟨_, Set.mem_singleton _, by assumption⟩
      | exact ⟨_, Set.mem_singleton _, trivial⟩
      | (refine ⟨_, ?_, by assumption⟩; simp only [mem_run_pure])
      | (refine ⟨_, ?_, trivial⟩; simp only [mem_run_pure])
  ))

/-! ### Controller refinement lemmas and tactic -/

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

open Lean Meta Elab Tactic in
/-- Unpack `SetM.run lhs ⊆ SetM.run rhs` (handling `HasSubset.Subset` and `Set.Subset`). -/
private def unpackSetMSubset (target : Expr) :
    Option ((Expr → Expr → Expr) × Expr × Expr × Expr × Expr) := do
  let target := target.consumeMData
  let (mkSub, lhsRun, rhsRun) ←
    if target.isAppOfArity ``HasSubset.Subset 4 || target.isAppOfArity ``LE.le 4 then
      some (fun l r => mkApp2 target.appFn!.appFn! l r, target.getArg! 2, target.getArg! 3)
    else if target.isAppOfArity ``Set.Subset 3 then
      some (fun l r => mkApp2 target.appFn!.appFn! l r, target.getArg! 1, target.getArg! 2)
    else
      none
  let lhsRun := lhsRun.consumeMData
  let rhsRun := rhsRun.consumeMData
  if lhsRun.isAppOfArity ``SetM.run 2 && rhsRun.isAppOfArity ``SetM.run 2 then
    some (mkSub, lhsRun, rhsRun, lhsRun.appArg!.consumeMData, rhsRun.appArg!.consumeMData)
  else
    none

open Lean Meta Elab Tactic in
/-- Unfold user-defined controller `def` heads on both sides of `SetM.run p ⊆ SetM.run q`. -/
elab "unfold_setm_subset_head" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if let some (mkSub, lhsRun, rhsRun, lhsProg, rhsProg) := unpackSetMSubset target then
    let lhs'? ← reduceSetMHead lhsProg
    let rhs'? ← reduceSetMHead rhsProg
    if lhs'?.isSome || rhs'?.isSome then
      let lhsNew := match lhs'? with | some p => mkApp lhsRun.appFn! p | none => lhsRun
      let rhsNew := match rhs'? with | some p => mkApp rhsRun.appFn! p | none => rhsRun
      let newGoal ← goal.replaceTargetDefEq (mkSub lhsNew rhsNew)
      replaceMainGoal [newGoal]

open Lean Meta Elab Tactic in
/-- Dispatch one structural step of `SetM.run p ⊆ SetM.run q` by inspecting the exact heads
of `p` and `q` (preventing spurious unification against `ensure` or `chooseFrom`). -/
elab "setm_subset_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, _, _, lhs, rhs) := unpackSetMSubset target
    | throwError "setm_subset_step: expected `SetM.run _ ⊆ SetM.run _`, got \
        {target.getAppFn} (arity {target.getAppNumArgs}): {target}"
  let lFn := lhs.getAppFn.consumeMData.constName?
  let rFn := rhs.getAppFn.consumeMData.constName?
  let isOrElse (n? : Option Name) : Bool :=
    n? == some ``OrElse.orElse || n? == some ``HOrElse.hOrElse
  if ← isDefEq lhs rhs then
    evalTactic (← `(tactic| exact Set.Subset.rfl))
  else if lFn == some ``CPSLib.abort then
    evalTactic (← `(tactic| exact CPSLib.EventRegionTactic.subset_abort))
  else if lFn == some ``Bind.bind && rFn == some ``Bind.bind then
    evalTactic (← `(tactic| apply CPSLib.EventRegionTactic.subset_bind))
  else if isOrElse lFn && isOrElse rFn then
    evalTactic (← `(tactic| apply CPSLib.EventRegionTactic.subset_orElse))
  else if lFn == some ``CPSLib.ensure && rFn == some ``CPSLib.ensure then
    evalTactic (← `(tactic| (
      apply CPSLib.EventRegionTactic.subset_ensure
      intro _
      try dsimp only at *
      first | assumption | linarith | grind)))
  else if lFn == some ``CPSLib.chooseFrom && rFn == some ``CPSLib.chooseFrom then
    evalTactic (← `(tactic| (
      apply CPSLib.EventRegionTactic.subset_chooseFrom
      intro _ _
      try dsimp only at *
      first | assumption | linarith | grind)))
  else if isOrElse rFn then
    evalTactic (← `(tactic| first
      | apply CPSLib.EventRegionTactic.subset_orElse_left
      | apply CPSLib.EventRegionTactic.subset_orElse_right))
  else if lFn == some ``ite || lFn == some ``dite || rFn == some ``ite || rFn == some ``dite then
    evalTactic (← `(tactic| split_ifs))
  else
    throwError "setm_subset_step: unsupported controller refinement shape:\n\
      lhs: {lhs}\nrhs: {rhs}"

open Lean Meta Elab Tactic in
/-- Introduce leading binders until the goal is a `⊆` (`HasSubset.Subset`, `LE.le`, or
`Set.Subset`). -/
elab "intro_until_subset" : tactic => do
  let mut goal ← getMainGoal
  while true do
    let target ← instantiateMVars (← goal.getType)
    let target := target.consumeMData
    if target.isAppOfArity ``HasSubset.Subset 4 || target.isAppOfArity ``LE.le 4 ||
        target.isAppOfArity ``Set.Subset 3 then
      break
    if target.isForall then
      let (_, goal') ← goal.intro1
      goal := goal'
    else
      break
  replaceMainGoal [goal]

/-- Recursively decompose `SetM.run p ⊆ SetM.run q` for imperative `SetM` controllers. -/
syntax "setm_subset" : tactic

macro_rules
  | `(tactic| setm_subset) =>
    `(tactic| (
      try exact Set.Subset.rfl
      try unfold_setm_subset_head
      try simp only [bind_assoc, pure_bind, bind_pure]
      try exact Set.Subset.rfl
      first
        | done
        | (setm_subset_step; all_goals (intro_until_subset; setm_subset))
    ))

/-- Prove `∀ st, domain st → inv st → SetM.run (c₁ st) ⊆ SetM.run (c₂ st)` for imperative
`SetM` controllers. -/
macro "controller_refines" : tactic =>
  `(tactic| (
    try simp only [and_imp]
    intro_until_subset
    setm_subset
  ))

end CPSLib.EventRegionTactic
