import CPSLib.Examples.ACASX.Extra.Simulation.Safeable.Progs
import CPSLib.Examples.ACASX.Extra.Simulation.Immediate.Refinement

/-!
# Equivalence of the supplied-round Model 5 programs

The rational simulator and the real program have the same final timed result set
for the same rational inputs and supplied rounds, under `BoundsQ`.
Nondeterministically choosing the real rounds recovers the original hybrid program.
-/

open CPSLib
open ACASX.Extra.Immediate.Simulation
  (cast_sign exactStep_cast mem_bind_iff mem_ensure_iff mem_pure_iff)

namespace ACASX.Extra.Safeable.Simulation

private theorem lexpl_cast (rp hp rv alo r h v w vlo : ℚ) :
    ACASX.Lexpl rp hp rv alo r h v w vlo ↔ Lexpl rp hp rv alo r h v w vlo := by
  dsimp [ACASX.Lexpl, ACASX.maxI, Lexpl, maxI]
  norm_cast

private theorem lexplBounded_cast (rp hp rv alo tl r h v w vlo : ℚ) :
    ACASX.LexplBounded rp hp rv alo tl r h v w vlo ↔
      LexplBounded rp hp rv alo tl r h v w vlo := by
  dsimp [ACASX.LexplBounded, ACASX.maxI, LexplBounded, maxI]
  norm_cast

private theorem uexplBounded_cast (rp hp rv aup tl r h v w vup : ℚ) :
    ACASX.UexplBounded rp hp rv aup tl r h v w vup ↔
      UexplBounded rp hp rv aup tl r h v w vup := by
  dsimp [ACASX.UexplBounded, ACASX.maxI, UexplBounded, maxI]
  norm_cast

private theorem lowerExit_cast (alo tl v w vlo : ℚ) :
    ACASX.lowerExit alo tl v w vlo =
      ((↑(lowerExit alo tl v w vlo).1 : ℝ), (↑(lowerExit alo tl v w vlo).2 : ℝ)) := by
  have branch : ((tl : ℝ) < ACASX.maxI v w vlo / alo) ↔ tl < maxI v w vlo / alo := by
    dsimp [ACASX.maxI, maxI]
    norm_cast
  by_cases h : tl < maxI v w vlo / alo <;>
    simp [ACASX.lowerExit, lowerExit, branch, h, ACASX.maxI, maxI]

private theorem upperExit_cast (aup tl v w vup : ℚ) :
    ACASX.upperExit aup tl v w vup =
      ((↑(upperExit aup tl v w vup).1 : ℝ), (↑(upperExit aup tl v w vup).2 : ℝ)) := by
  have branch : ((tl : ℝ) < ACASX.maxI v w vup / aup) ↔ tl < maxI v w vup / aup := by
    dsimp [ACASX.maxI, maxI]
    norm_cast
  by_cases h : tl < maxI v w vup / aup <;>
    simp [ACASX.upperExit, upperExit, branch, h, ACASX.maxI, maxI]

private theorem cexplSafeable_cast (rp hp rv alo aup tl r h v w vlo vloEx vup vupEx : ℚ) :
    ACASX.CexplSafeable rp hp rv alo aup tl r h v w vlo vloEx vup vupEx ↔
      CexplSafeable rp hp rv alo aup tl r h v w vlo vloEx vup vupEx := by
  dsimp only [ACASX.CexplSafeable, ACASX.LexplSafeable, ACASX.UexplSafeable,
    CexplSafeable, LexplSafeable, UexplSafeable]
  rw [lowerExit_cast, upperExit_cast, lexplBounded_cast, uexplBounded_cast]
  simp only [← Rat.cast_mul, ← Rat.cast_sub, ← Rat.cast_neg, lexpl_cast]

private theorem safeable_cast (p : Parameters) (bounds : BoundsQ p) (horizon : 0 ≤ p.horizon)
    (state : TimedState) (advisory : AdvisoryQ) :
    SafeableQ p { state with clock := 0 } advisory = true ↔
      advisory.toReal.SafeableFor state.encounter.toReal p.rp p.hp p.rv p.alo p.aup
        (p.duration horizon) 0 p.vloEx p.vupEx := by
  have hb : Bounds p.rp p.hp p.rv p.alo :=
    (Immediate.Simulation.bounds_cast ⟨p.rp, p.hp, p.rv, p.alo⟩).mpr bounds.1
  have ha : (p.alo : ℝ) ≤ p.aup := by exact_mod_cast bounds.2.1
  rw [← safeable_regions_equivalent _ _ _ _ _ _ _ _ _ _ hb ha]
  simp only [SafeableQ, decide_eq_true_eq, sub_zero, TwoSidedAdvisory.SafeableForExplicit,
    Parameters.duration, AdvisoryQ.toReal, Immediate.Simulation.State.toReal, ← cast_sign,
    cexplSafeable_cast]

/-- The executable checks for one supplied flight. -/
private def AdmissibleQ (p : Parameters) (advisory : AdvisoryQ) (state : TimedState)
    (command : Command) : Prop :=
  0 ≤ command.duration ∧ state.clock ≤ p.horizon ∧
    state.clock + command.duration ≤ p.horizon ∧
    Complies p advisory state.encounter.v command.acceleration ∧
    Complies p advisory (state.encounter.v + command.acceleration * command.duration)
      command.acceleration

instance (p : Parameters) (advisory : AdvisoryQ) (state : TimedState) (command : Command) :
    Decidable (AdmissibleQ p advisory state command) := inferInstanceAs (Decidable (_ ∧ _))

/-- Exact rational update of the encounter and advisory clock. -/
private def flightEndQ (p : Parameters) (state : TimedState) (command : Command) : TimedState :=
  ⟨Immediate.Simulation.exactStep p.rv state.encounter command, state.clock + command.duration⟩

/-- Run a round's flights, retaining the trace in reverse order during the loop. -/
private def flightsQ (p : Parameters) (advisory : AdvisoryQ) (commands : List Command)
    (initial : TimedState × List FlightEntry) : Option (TimedState × List FlightEntry) :=
  forIn commands initial fun command (state, flights) => do
    unless AdmissibleQ p advisory state command do none
    let after := flightEndQ p state command
    return .yield (after, ⟨command, after⟩ :: flights)

/-- Run the supplied rounds, retaining the trace in reverse order during the loop. -/
private def roundsQ (p : Parameters) (rounds : List Round)
    (initial : TimedState × List Entry) : Option (TimedState × List Entry) :=
  forIn rounds initial fun round (state, trace) => do
    let reset := { state with clock := 0 }
    unless SafeableQ p reset round.advisory do none
    let (after, flights) ← flightsQ p round.advisory round.flights (reset, [])
    return .yield (after, ⟨round.advisory, state, after, flights.reverse⟩ :: trace)



private theorem complies_cast (p : Parameters) (advisory : AdvisoryQ) (v a : ℚ) :
    advisory.toReal.lowerAdvisory.IsSatisfiedLo v a p.alo ∧
      advisory.toReal.upperAdvisory.IsSatisfiedUp v a p.aup ↔ Complies p advisory v a := by
  dsimp [TwoSidedAdvisory.lowerAdvisory, TwoSidedAdvisory.upperAdvisory, Advisory.IsSatisfiedLo,
    Advisory.IsSatisfiedUp, AdvisoryQ.toReal, Complies]
  rw [← cast_sign]
  norm_cast

private theorem flightEnd_cast (p : Parameters) (state : TimedState) (command : Command) :
    (flightEndQ p state command).toReal =
      (Immediate.arrival state.encounter.toReal p.rv command.acceleration command.duration,
        (state.clock : ℝ) + command.duration) := by
  simp [flightEndQ, TimedState.toReal, exactStep_cast, Rat.cast_add]

/-- Both compliance conditions hold between the endpoints of a constant-acceleration flight. -/
private theorem complies_between (advisory : TwoSidedAdvisory) (alo aup v a T t : ℝ)
    (ht : t ∈ Set.Icc 0 T)
    (start : advisory.lowerAdvisory.IsSatisfiedLo v a alo ∧
      advisory.upperAdvisory.IsSatisfiedUp v a aup)
    (finish : advisory.lowerAdvisory.IsSatisfiedLo (v + a * T) a alo ∧
      advisory.upperAdvisory.IsSatisfiedUp (v + a * T) a aup) :
    advisory.lowerAdvisory.IsSatisfiedLo (v + a * t) a alo ∧
      advisory.upperAdvisory.IsSatisfiedUp (v + a * t) a aup := by
  dsimp only [Advisory.IsSatisfiedLo, Advisory.IsSatisfiedUp, TwoSidedAdvisory.lowerAdvisory,
    TwoSidedAdvisory.upperAdvisory] at start finish ⊢
  let w := advisory.direction.sign
  by_cases hs : 0 ≤ w * a
  · have h₀ : w * v ≤ w * (v + a * t) := by
      nlinarith only [mul_nonneg hs ht.1]
    have h₁ : w * (v + a * t) ≤ w * (v + a * T) := by
      nlinarith only [mul_nonneg hs (sub_nonneg.mpr ht.2)]
    exact ⟨start.1.imp (fun h => h.trans h₀) id,
      finish.2.imp (fun h => ⟨h₁.trans h.1, h.2⟩) id⟩
  · have hs' : w * a ≤ 0 := le_of_not_ge hs
    have h₀ : w * (v + a * t) ≤ w * v := by
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hs' ht.1]
    have h₁ : w * (v + a * T) ≤ w * (v + a * t) := by
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hs' (sub_nonneg.mpr ht.2)]
    exact ⟨finish.1.imp (fun h => h.trans h₁) id,
      start.2.imp (fun h => ⟨h₀.trans h.1, h.2⟩) id⟩

/-- Real flight along the exact constant-acceleration solution. -/
private noncomputable def flightR (p : Parameters) (horizon : 0 ≤ p.horizon)
    (advisory : TwoSidedAdvisory) (command : CommandR) (state : Encounter × ℝ) :
    SetM (Encounter × ℝ) := do
  ensure (0 ≤ command.duration)
  ensure (∀ t ∈ Set.Icc 0 command.duration,
    domainClocked p.alo p.aup (.bounded (p.duration horizon)) command.acceleration advisory
      (Safeable.flight state.1 p.rv command.acceleration state.2 t))
  return (Immediate.arrival state.1 p.rv command.acceleration command.duration,
    state.2 + command.duration)

private noncomputable def flightsR (p : Parameters) (horizon : 0 ≤ p.horizon)
    (advisory : TwoSidedAdvisory) (commands : List CommandR) (state : Encounter × ℝ) :
    SetM (Encounter × ℝ) := do
  let mut current := state
  for command in commands do
    current ← flightR p horizon advisory command current
  return current

private theorem flightR_mem (p : Parameters) (horizon : 0 ≤ p.horizon)
    (advisory : AdvisoryQ) (state : TimedState) (command : Command) (after : Encounter × ℝ) :
    after ∈ SetM.run (flightR p horizon advisory.toReal (commandToReal command) state.toReal) ↔
      AdmissibleQ p advisory state command ∧ after = (flightEndQ p state command).toReal := by
  rw [flightEnd_cast]
  simp only [flightR, mem_bind_iff, mem_ensure_iff, mem_pure_iff, exists_and_left, exists_const,
    commandToReal, TimedState.toReal, domainClocked, Safeable.flight, TimeHorizon.includes,
    Parameters.duration, sub_zero]
  constructor
  · rintro ⟨hT, hdom, rfl⟩
    have h₀ := hdom 0 ⟨le_rfl, hT⟩
    have h₁ := hdom command.duration ⟨hT, le_rfl⟩
    simp only [add_zero, mul_zero] at h₀
    refine ⟨⟨by exact_mod_cast hT, ?_, ?_, (complies_cast _ _ _ _).mp h₀.2, ?_⟩, rfl⟩
    · exact_mod_cast h₀.1
    · exact_mod_cast h₁.1
    · apply (complies_cast _ _ _ _).mp
      push_cast
      exact h₁.2
  · rintro ⟨⟨hT, _, hclock, h₀, h₁⟩, rfl⟩
    have hT' : (0 : ℝ) ≤ command.duration := by exact_mod_cast hT
    have hclock' : (state.clock : ℝ) + command.duration ≤ p.horizon := by exact_mod_cast hclock
    have h₀' := (complies_cast _ _ _ _).mpr h₀
    have h₁' := (complies_cast _ _ _ _).mpr h₁
    push_cast at h₁'
    refine ⟨hT', fun t ht => ⟨?_, complies_between _ _ _ _ _ _ _ ht h₀' h₁'⟩, rfl⟩
    linarith [ht.2]


private theorem flightsQ_cons (p : Parameters) (advisory : AdvisoryQ) (command : Command)
    (commands : List Command) (state : TimedState) (prior : List FlightEntry) :
    flightsQ p advisory (command :: commands) (state, prior) =
      if AdmissibleQ p advisory state command then
        let after := flightEndQ p state command
        flightsQ p advisory commands (after, ⟨command, after⟩ :: prior)
      else none := by
  simp only [flightsQ, List.forIn_cons]
  split <;> rfl

private theorem flightsR_cons (p : Parameters) (horizon : 0 ≤ p.horizon)
    (advisory : TwoSidedAdvisory) (command : CommandR) (commands : List CommandR)
    (state : Encounter × ℝ) :
    flightsR p horizon advisory (command :: commands) state =
      flightR p horizon advisory command state >>= flightsR p horizon advisory commands := by
  simp only [flightsR, List.forIn_cons, bind_assoc, pure_bind, bind_pure]
  apply bind_congr
  intro next
  simp only [flightsR, bind_pure]

private theorem flightHeight_eq (h v a T : ℝ) :
    h - (a / 2 * T ^ 2 + v * T) = h - v * T - a * T ^ 2 / 2 := by
  ring

private theorem progR_cons (p : Parameters) (horizon : 0 ≤ p.horizon)
    (round : RoundR) (rounds : List RoundR) (state : Encounter × ℝ)
    (advisory : TwoSidedAdvisory) :
    safeableResponseProgR p horizon (round :: rounds) state advisory = (do
      ensure (round.advisory.SafeableFor state.1 p.rp p.hp p.rv p.alo p.aup
        (p.duration horizon) 0 p.vloEx p.vupEx)
      let after ← flightsR p horizon round.advisory round.flights (state.1, 0)
      safeableResponseProgR p horizon rounds after round.advisory) := by
  simp only [safeableResponseProgR, List.forIn_cons, flightsR, flightR, Immediate.arrival,
    Immediate.flight, displacement, flightHeight_eq, bind_assoc, pure_bind, bind_pure]

private theorem flightsR_mem (p : Parameters) (horizon : 0 ≤ p.horizon)
    (advisory : AdvisoryQ) (commands : List Command) (state : TimedState)
    (prior : List FlightEntry) (after : Encounter × ℝ) :
    after ∈ SetM.run (flightsR p horizon advisory.toReal (commands.map commandToReal)
      state.toReal) ↔
      ∃ final flights, flightsQ p advisory commands (state, prior) = some (final, flights) ∧
        after = final.toReal := by
  induction commands generalizing state prior with
  | nil =>
    simp [flightsR, flightsQ]
  | cons command commands ih =>
    rw [List.map_cons, flightsR_cons, mem_bind_iff, flightsQ_cons]
    simp only [flightR_mem]
    by_cases h : AdmissibleQ p advisory state command
    · simpa only [h, true_and, ite_true, exists_eq_left] using
        ih (flightEndQ p state command) (⟨command, flightEndQ p state command⟩ :: prior)
    · simp [h]

private theorem roundsQ_cons (p : Parameters) (round : Round) (rounds : List Round)
    (state : TimedState) (prior : List Entry) :
    roundsQ p (round :: rounds) (state, prior) =
      if SafeableQ p { state with clock := 0 } round.advisory then do
        let (after, flights) ← flightsQ p round.advisory round.flights
          ({ state with clock := 0 }, [])
        roundsQ p rounds (after, ⟨round.advisory, state, after, flights.reverse⟩ :: prior)
      else none := by
  simp only [roundsQ, List.forIn_cons]
  split
  · cases flightsQ p round.advisory round.flights ({ state with clock := 0 }, []) <;> rfl
  · rfl

private theorem roundsR_mem (p : Parameters) (bounds : BoundsQ p) (horizon : 0 ≤ p.horizon)
    (rounds : List Round)
    (initial state : TimedState) (advisory active : AdvisoryQ) (prior : List Entry)
    (priorResult : finish initial advisory prior.reverse =
      { encounter := state.encounter.toReal, advisory := active.toReal, t := state.clock })
    (result : TimedResult) :
    result ∈ SetM.run (safeableResponseProgR p horizon (rounds.map Round.toReal)
      state.toReal active.toReal) ↔
      ∃ final trace, roundsQ p rounds (state, prior) = some (final, trace) ∧
        result = finish initial advisory trace.reverse := by
  induction rounds generalizing state active prior with
  | nil =>
    simp [safeableResponseProgR, roundsQ, TimedState.toReal, priorResult]
  | cons round rounds ih =>
    rw [List.map_cons, progR_cons, roundsQ_cons]
    simp only [mem_bind_iff, mem_ensure_iff, exists_and_left, exists_const, Round.toReal]
    let reset : TimedState := { state with clock := 0 }
    have hreset : reset.toReal = (state.toReal.1, 0) := by simp [reset, TimedState.toReal]
    rw [← hreset]
    change (round.advisory.toReal.SafeableFor state.encounter.toReal p.rp p.hp p.rv p.alo p.aup
      (p.duration horizon) 0 p.vloEx p.vupEx ∧
      ∃ after ∈ SetM.run (flightsR p horizon round.advisory.toReal
        (round.flights.map commandToReal) reset.toReal),
        result ∈ SetM.run (safeableResponseProgR p horizon (rounds.map Round.toReal)
          after round.advisory.toReal)) ↔ _
    rw [← safeable_cast p bounds horizon state round.advisory]
    simp only [flightsR_mem p horizon round.advisory round.flights reset ([])]
    by_cases hguard : SafeableQ p reset round.advisory = true
    · simp only [show SafeableQ p { state with clock := 0 } round.advisory = true from hguard,
        true_and, ite_true]
      change _ ↔ ∃ final trace,
        ((flightsQ p round.advisory round.flights (reset, [])) >>= fun (after, flights) =>
          roundsQ p rounds (after, ⟨round.advisory, state, after, flights.reverse⟩ :: prior)) =
          some (final, trace) ∧ result = finish initial advisory trace.reverse
      cases hflights : flightsQ p round.advisory round.flights (reset, []) with
      | none => simp
      | some out =>
        obtain ⟨after, flights⟩ := out
        simpa only [Option.some.injEq, Prod.mk.injEq, and_assoc, exists_and_left,
          exists_eq_left', exists_eq_left, Option.bind_eq_bind, Option.bind_some] using
          ih after round.advisory
            (⟨round.advisory, state, after, flights.reverse⟩ :: prior) (by simp [finish, finishQ])
    · simp [show ¬SafeableQ p { state with clock := 0 } round.advisory = true from hguard]

/-- Under parameter bounds, Q and R agree on the final encounter, advisory, and clock. -/
theorem progQ_equiv_real (p : Parameters) (rounds : List Round) (bounds : BoundsQ p) :
    Equiv (rationalExecution p rounds)
      (fun (state : TimedState) (advisory : AdvisoryQ) =>
        safeableResponseProgR p bounds.2.2 (rounds.map Round.toReal) state.toReal advisory.toReal)
      (fun _ => True) := by
  rintro ⟨initial, advisory⟩ _
  ext result
  change (∃ trace, safeableResponseProgQ p initial advisory rounds = some trace ∧
    result = finish initial advisory trace) ↔
    result ∈ SetM.run (safeableResponseProgR p bounds.2.2 (rounds.map Round.toReal)
      initial.toReal advisory.toReal)
  rw [roundsR_mem p bounds bounds.2.2 rounds initial initial advisory advisory [] rfl result]
  change (∃ trace, ((roundsQ p rounds (initial, [])) >>= fun s => some s.2.reverse) =
    some trace ∧ result = finish initial advisory trace) ↔ _
  cases roundsQ p rounds (initial, []) with
  | none => simp
  | some out =>
    obtain ⟨_, _⟩ := out
    simp


/-! ## Equivalence with the original hybrid program -/

private theorem setM_ext {α : Type} {x y : SetM α}
    (h : ∀ a, a ∈ SetM.run x ↔ a ∈ SetM.run y) : x = y :=
  Set.ext h

private theorem mem_choose_iff (x : α) : x ∈ SetM.run (choose α) ↔ True :=
  iff_true_intro (Set.mem_univ x)

private theorem mem_evolve_iff [Evolvable α σ]
    (ode : α) (domain : σ → Prop) (initial final : σ) :
    final ∈ SetM.run (evolve ode domain initial) ↔
      ∃ T ≥ (0 : ℝ), ∃ path : ℝ → σ,
        IsEvolution path (Evolvable.denotation ode) domain initial T ∧ final = path T := by
  unfold evolve evolveSemantic
  change (final ∈ ⋃ T ∈ {d : ℝ | 0 ≤ d},
    ⋃ path ∈ {f : ℝ → σ |
      IsEvolution f (Evolvable.denotation ode) domain initial T}, {path T}) ↔ _
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_prop]

private def originalFlight (p : Parameters) (horizon : 0 ≤ p.horizon)
    (advisory : TwoSidedAdvisory) (state : Encounter × ℝ) : SetM (Encounter × ℝ) := do
  let a ← choose ℝ
  let (r, h, v, clock) ← evolve (motionClockedODE p.rv a)
    (domainClocked p.alo p.aup (.bounded (p.duration horizon)) a advisory)
    (state.1.r, state.1.h, state.1.v, state.2)
  return (⟨r, h, v⟩, clock)

private theorem originalFlight_eq (p : Parameters) (horizon : 0 ≤ p.horizon)
    (advisory : TwoSidedAdvisory) (state : Encounter × ℝ) :
    originalFlight p horizon advisory state =
      (choose CommandR >>= fun command => flightR p horizon advisory command state) := by
  apply setM_ext
  intro after
  simp only [originalFlight, flightR, mem_bind_iff, mem_ensure_iff, mem_pure_iff,
    exists_and_left, exists_const, mem_evolve_iff, mem_choose_iff, true_and]
  constructor
  · rintro ⟨a, _, ⟨T, hT, path, hevo, rfl⟩, rfl⟩
    have solution : ∀ t ∈ Set.Icc 0 T,
        path t = Safeable.flight state.1 p.rv a state.2 t := by
      apply ACASX.Scalar.clocked_solution
        (p.rv : ℝ) a state.1.r state.1.h state.1.v state.2 T _ path
      simpa only [show motionClockedODE (p.rv : ℝ) a = ACASX.Scalar.clockedMotion p.rv a from
        funext fun ⟨_, _, _, _⟩ => rfl] using hevo
    refine ⟨⟨a, T⟩, hT, ?_, ?_⟩
    · intro t ht
      rw [← solution t ht]
      exact hevo.2.1 t ht
    · rw [solution T ⟨hT, le_rfl⟩]
      rfl
  · rintro ⟨command, hT, hdomain, rfl⟩
    let path := Safeable.flight state.1 p.rv command.acceleration state.2
    refine ⟨command.acceleration, path command.duration,
      ⟨command.duration, hT, path, ?_, rfl⟩, rfl⟩
    exact ⟨by simp [path, Safeable.flight, displacement], hdomain,
      fun t _ =>
        (Safeable.flight_derivative state.1 p.rv command.acceleration state.2 t).hasDerivWithinAt⟩

private def runList (step : α → σ → SetM σ) (choices : List α) (state : σ) : SetM σ :=
  forIn choices state fun choice current => do
    let next ← step choice current
    return .yield next

private theorem runList_cons (step : α → σ → SetM σ) (choice : α) (choices : List α)
    (state : σ) :
    runList step (choice :: choices) state =
      step choice state >>= runList step choices := by
  simp only [runList, List.forIn_cons, bind_assoc, pure_bind]
  exact bind_congr (fun _ => rfl)

private def runCount (step : σ → SetM σ) (state : σ) : SetM σ := do
  let n ← choose ℕ
  forIn [:n] state fun _ current => do
    let next ← step current
    return .yield next

/-- A counted loop chooses exactly one list entry per iteration. -/
private theorem countLoop_mem {α σ : Type} (step : α → σ → SetM σ) (slots : List ℕ)
    (state final : σ) :
    final ∈ SetM.run (runList (fun _ current => choose α >>= fun a => step a current)
      slots state) ↔
    ∃ choices : List α, choices.length = slots.length ∧
      final ∈ SetM.run (runList step choices state) := by
  induction slots generalizing state with
  | nil =>
    constructor
    · intro h
      exact ⟨[], rfl, h⟩
    · rintro ⟨choices, hlen, h⟩
      cases choices with
      | nil => exact h
      | cons => simp at hlen
  | cons slot slots ih =>
    simp only [runList_cons, mem_bind_iff, mem_choose_iff, true_and]
    constructor
    · rintro ⟨next, ⟨a, ha⟩, htail⟩
      obtain ⟨tail, hlen, hrun⟩ := (ih next).mp htail
      refine ⟨a :: tail, by simp [hlen], ?_⟩
      rw [runList_cons, mem_bind_iff]
      exact ⟨next, ha, hrun⟩
    · rintro ⟨choices, hlen, hrun⟩
      cases choices with
      | nil => simp at hlen
      | cons a tail =>
        rw [runList_cons, mem_bind_iff] at hrun
        obtain ⟨next, ha, htail⟩ := hrun
        exact ⟨next, ⟨a, ha⟩, (ih next).mpr ⟨tail, by simpa using hlen, htail⟩⟩

private theorem runCount_eq {α σ : Type} (step : α → σ → SetM σ) (state : σ) :
    runCount (fun current => choose α >>= fun a => step a current) state =
      (choose (List α) >>= fun choices => runList step choices state) := by
  apply setM_ext
  intro final
  simp only [runCount, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, mem_bind_iff, mem_choose_iff, true_and]
  change (∃ n, final ∈ SetM.run (runList (fun _ current => choose α >>= fun a => step a current)
    (List.range' 0 n) state)) ↔ _
  simp only [countLoop_mem, List.length_range']
  constructor
  · rintro ⟨_, choices, _, hrun⟩
    exact ⟨choices, hrun⟩
  · rintro ⟨choices, hrun⟩
    exact ⟨choices.length, choices, rfl, hrun⟩

private def originalRound (p : Parameters) (horizon : 0 ≤ p.horizon)
    (state : Encounter × TwoSidedAdvisory × ℝ) :
    SetM (Encounter × TwoSidedAdvisory × ℝ) := do
  let active ← choose TwoSidedAdvisory
  ensure (active.SafeableFor state.1 p.rp p.hp p.rv p.alo p.aup
    (p.duration horizon) 0 p.vloEx p.vupEx)
  let (after, clock) ← runCount (originalFlight p horizon active) (state.1, 0)
  return (after, active, clock)

private def roundR (p : Parameters) (horizon : 0 ≤ p.horizon)
    (round : RoundR) (state : Encounter × TwoSidedAdvisory × ℝ) :
    SetM (Encounter × TwoSidedAdvisory × ℝ) := do
  ensure (round.advisory.SafeableFor state.1 p.rp p.hp p.rv p.alo p.aup
    (p.duration horizon) 0 p.vloEx p.vupEx)
  let (after, clock) ← flightsR p horizon round.advisory round.flights (state.1, 0)
  return (after, round.advisory, clock)

private theorem flightsR_eq_runList (p : Parameters) (horizon : 0 ≤ p.horizon)
    (advisory : TwoSidedAdvisory) (choices : List CommandR) (state : Encounter × ℝ) :
    flightsR p horizon advisory choices state =
      runList (flightR p horizon advisory) choices state := by
  simp only [flightsR, runList, bind_pure]

private theorem originalRound_eq (p : Parameters) (horizon : 0 ≤ p.horizon)
    (state : Encounter × TwoSidedAdvisory × ℝ) :
    originalRound p horizon state =
      (choose RoundR >>= fun round => roundR p horizon round state) := by
  apply setM_ext
  intro final
  have flightEq (adv : TwoSidedAdvisory) :
      originalFlight p horizon adv =
        fun current => choose CommandR >>= fun command => flightR p horizon adv command current :=
    funext (originalFlight_eq p horizon adv)
  simp only [originalRound, roundR, flightEq, runCount_eq, flightsR_eq_runList, bind_assoc,
    mem_bind_iff, mem_ensure_iff, mem_pure_iff, exists_and_left, exists_const,
    mem_choose_iff, true_and]
  constructor
  · rintro ⟨advisory, hsafe, commands, after, hafter, rfl⟩
    exact ⟨⟨advisory, commands⟩, hsafe, after, hafter, rfl⟩
  · rintro ⟨round, hsafe, after, hafter, rfl⟩
    exact ⟨round.advisory, hsafe, round.flights, after, hafter, rfl⟩

private theorem original_eq_runCount (p : Parameters) (horizon : 0 ≤ p.horizon)
    (initial : Encounter) (advisory : TwoSidedAdvisory) (clock : ℝ) :
    safeableResponseProg p.rp p.hp p.rv p.alo p.aup (p.duration horizon) p.vloEx p.vupEx
      initial advisory clock = (do
        let (encounter, active, t) ← runCount (originalRound p horizon)
          (initial, advisory, clock)
        return { encounter, advisory := active, t }) := by
  simp only [safeableResponseProg, clockedResponseProg, runCount, originalRound,
    originalFlight, bind_assoc, pure_bind]

private theorem progR_eq_runList (p : Parameters) (horizon : 0 ≤ p.horizon)
    (rounds : List RoundR) (initial : Encounter × ℝ) (advisory : TwoSidedAdvisory) :
    safeableResponseProgR p horizon rounds initial advisory = (do
      let (encounter, active, t) ← runList (roundR p horizon) rounds
        (initial.1, advisory, initial.2)
      return { encounter, advisory := active, t }) := by
  simp only [safeableResponseProgR, runList, roundR, flightsR, flightR, Immediate.arrival,
    Immediate.flight, displacement, flightHeight_eq, bind_assoc, pure_bind, bind_pure]

/-- Nondeterministically choosing real rounds reproduces all outcomes of the original Model 5 HP. -/
theorem progR_equiv_original (p : Parameters) (horizon : 0 ≤ p.horizon) :
    Equiv
      (fun (initial : Encounter) (advisory : TwoSidedAdvisory) (clock : ℝ) => (do
        let rounds ← choose (List RoundR)
        safeableResponseProgR p horizon rounds (initial, clock) advisory : SetM TimedResult))
      (safeableResponseProg p.rp p.hp p.rv p.alo p.aup (p.duration horizon) p.vloEx p.vupEx)
      (fun _ => True) := by
  rintro ⟨initial, advisory, clock⟩ _
  change SetM.run (choose (List RoundR) >>= fun rounds =>
    safeableResponseProgR p horizon rounds (initial, clock) advisory) =
    SetM.run (safeableResponseProg p.rp p.hp p.rv p.alo p.aup (p.duration horizon)
      p.vloEx p.vupEx initial advisory clock)
  rw [original_eq_runCount]
  have roundEq : originalRound p horizon =
      fun current => choose RoundR >>= fun round => roundR p horizon round current :=
    funext (originalRound_eq p horizon)
  simp only [progR_eq_runList, roundEq, runCount_eq, bind_assoc]

/-- Every accepted bounded Q result is an outcome of the original Model 5 HP. -/
theorem progQ_refines_original (p : Parameters) (rounds : List Round) (bounds : BoundsQ p) :
    Refines (rationalExecution p rounds)
      (fun (state : TimedState) (advisory : AdvisoryQ) =>
        safeableResponseProg p.rp p.hp p.rv p.alo p.aup (p.duration bounds.2.2)
          p.vloEx p.vupEx state.encounter.toReal advisory.toReal state.clock)
      (fun _ => True) := by
  rintro ⟨initial, advisory⟩ _ result run
  have realRun := (progQ_equiv_real p rounds bounds).refines_left
    (initial, advisory) trivial run
  apply (progR_equiv_original p bounds.2.2).refines_left
    (initial.encounter.toReal, advisory.toReal, (initial.clock : ℝ)) trivial
  exact (mem_bind_iff _ _ _).mpr
    ⟨rounds.map Round.toReal, Set.mem_univ _, realRun⟩

/-- At a clock within the horizon, the executable initial guard agrees with the HP guard. -/
theorem initial_safeable_cast (p : Parameters) (bounds : BoundsQ p)
    (state : TimedState) (advisory : AdvisoryQ) (clock : state.clock ≤ p.horizon) :
    SafeableQ p state advisory = true ↔
      advisory.toReal.SafeableFor state.encounter.toReal p.rp p.hp p.rv p.alo p.aup
        (p.duration bounds.2.2) state.clock p.vloEx p.vupEx := by
  let remaining := { p with horizon := p.horizon - state.clock }
  have remainingBounds : BoundsQ remaining := ⟨bounds.1, bounds.2.1, sub_nonneg.mpr clock⟩
  have hremain : (0 : ℝ) ≤ (p.horizon : ℝ) - (state.clock : ℝ) := by
    exact_mod_cast (sub_nonneg.mpr clock : 0 ≤ p.horizon - state.clock)
  have hp : (0 : ℝ) ≤ p.horizon := by exact_mod_cast bounds.2.2
  have check : SafeableQ p state advisory =
      SafeableQ remaining { state with clock := 0 } advisory := by
    simp only [SafeableQ, remaining, sub_zero]
  rw [check]
  refine (safeable_cast remaining remainingBounds remainingBounds.2.2 state advisory).trans ?_
  simp only [Representation.safeableFor_iff, Parameters.duration, remaining, Rat.cast_sub,
    Scalar.CimplSafeable, Scalar.LimplBounded, Scalar.UimplBounded, sub_zero,
    not_lt.mpr hremain, not_lt.mpr hp, or_false]

/-- An accepted run whose initial checks pass ends outside NMAC in exact Q arithmetic. -/
theorem accepted_endpoint_safe (p : Parameters) (initial : TimedState)
    (advisory : AdvisoryQ) (rounds : List Round) (trace : List Entry)
    (bounds : BoundsQ p) (clock : initial.clock ≤ p.horizon)
    (region : SafeableQ p initial advisory = true)
    (accepted : safeableResponseProgQ p initial advisory rounds = some trace) :
    let final := (finishQ initial advisory trace).1.encounter
    ¬ (|final.r| ≤ p.rp ∧ |final.h| ≤ p.hp) := by
  have realBounds := (Immediate.Simulation.bounds_cast ⟨p.rp, p.hp, p.rv, p.alo⟩).mpr bounds.1
  have haccel : (p.alo : ℝ) ≤ p.aup := by exact_mod_cast bounds.2.1
  have hclock : (initial.clock : ℝ) ≤ (p.duration bounds.2.2).val := by
    change (initial.clock : ℝ) ≤ (p.horizon : ℝ)
    exact_mod_cast clock
  have run := progQ_refines_original p rounds bounds (initial, advisory) trivial
    (show finish initial advisory trace ∈ SetM.run (rationalExecution p rounds initial advisory)
      from ⟨trace, accepted, rfl⟩)
  have safe := (safeable_safe _ _ _ _ _ _ _ _ _ _ _
    realBounds haccel hclock ((initial_safeable_cast p bounds initial advisory clock).mp region)
    _ run).1
  let final := (finishQ initial advisory trace).1.encounter
  change ¬ (|final.r| ≤ p.rp ∧ |final.h| ≤ p.hp)
  change NoNMAC p.rp p.hp final.toReal at safe
  dsimp only [NoNMAC, Immediate.Simulation.State.toReal] at safe
  rintro ⟨hr, hh⟩
  have r_le : |(final.r : ℝ)| ≤ p.rp := by exact_mod_cast hr
  have h_le : |(final.h : ℝ)| ≤ p.hp := by exact_mod_cast hh
  exact safe.elim (not_lt_of_ge r_le) (not_lt_of_ge h_le)

end ACASX.Extra.Safeable.Simulation
