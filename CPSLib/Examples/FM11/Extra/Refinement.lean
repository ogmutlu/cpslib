import CPSLib.Core.Refinement
import CPSLib.Examples.FM11.Model
import CPSLib.Tactic.OdeDeriv

/-!
# Time-triggered local lane control refines event-triggered control

This example instantiates `CPSLib.TimeRefinesEvent.timeProg_refines_eventProg`.
The physical state contains positions and velocities; a control assigns constant
accelerations to both cars. The leader remains nondeterministic in `[-B, A]`.
As in dRL Section 6.4, the time-triggered follower brakes at exactly `-B`, and
there is no separate stopped-car branch. These are adaptations of `FM11.llc`,
not an identification with its original three-branch controller.

The event region is the nonnegative stopping-distance margin. Its complementary
closed region uses the opposite inequality, so the two regions share their
boundary. Normal control at that boundary must brake; away from the boundary,
the event-triggered controller may choose any bounded acceleration.
-/

open CPSLib Std.WP

namespace FM11.LLCRefinement

set_option experimental.vcgen true

abbrev State := (Car → ℝ) × (Car → ℝ)
abbrev Control := Car → ℝ

/-- The control is held constant while positions and velocities evolve. -/
@[simp] def motion (f l : Car) (a : Control) : Set Car × (State → State) :=
  ({f, l}, fun (_x, v) => (v, a))

/-- Both cars move forward or remain stopped. -/
def domain (f l : Car) (s : State) : Prop := 0 ≤ s.2 f ∧ 0 ≤ s.2 l

/-- The scaled difference of the leader's and follower's stopping positions. -/
def margin (b B : ℝ) (f l : Car) (s : State) : ℝ :=
  2 * b * B * (s.1 l - s.1 f) + b * s.2 l ^ 2 - B * s.2 f ^ 2

def eventRegion (b B : ℝ) (f l : Car) (s : State) : Prop := 0 ≤ margin b B f l s

def complementRegion (b B : ℝ) (f l : Car) (s : State) : Prop :=
  margin b B f l s ≤ 0

/-- Both accelerations stay within the original LLC bounds. -/
def bounds (A B : ℝ) (f l : Car) (a : Control) : Prop :=
  -B ≤ a f ∧ a f ≤ A ∧ -B ≤ a l ∧ a l ≤ A

/-- At the event boundary the follower must brake. -/
def eventGuard (A b B : ℝ) (f l : Car) (s : State) (a : Control) : Prop :=
  bounds A B f l a ∧ (a f ≤ -b ∨ 0 < margin b B f l s)

/-- Braking remains available for every admissible leader acceleration. -/
def timeGuard (A b B ε : ℝ) (f l : Car) (s : State) (a : Control) : Prop :=
  bounds A B f l a ∧ (a f = -B ∨ Safe_ε A b B ε s.1 s.2 f l)

/-- A fixed fallback required by the generic template; the guarded branch also
allows follower braking with any bounded leader acceleration. -/
def evade (B : ℝ) : Control := fun _ => -B

/-- Event-triggered LLC in the core theorem's curried `do`-notation representation. -/
abbrev eventLLC (A b B : ℝ) (f l : Car) :=
  TimeRefinesEvent.eventProg (evade B) (eventGuard A b B f l) (motion f l)
    (eventRegion b B f l) (complementRegion b B f l) (domain f l)

/-- Time-triggered LLC with the FM11 response-time guard. -/
abbrev timeLLC (A b B ε : ℝ) (f l : Car) :=
  TimeRefinesEvent.timeProg (evade B) (timeGuard A b B ε f l) (motion f l)
    (domain f l) ε

private theorem margin_hasPrime (b B : ℝ) (f l : Car) (a : Control)
    (D : State × ℝ → Prop) :
    HasPrime (Evolvable.denotation (motion f l a, TimeRefinesEvent.time)) D
      (fun (s, _) => margin b B f l s)
      (fun ((_, v), _) => 2 * b * v l * (B + a l) - 2 * B * v f * (b + a f)) := by
  ode_deriv [margin, motion, TimeRefinesEvent.time]

private theorem braking_preserves (b B : ℝ) (hb : 0 < b) (hB : 0 < B)
    (f l : Car) (a : Control) (hal : -B ≤ a l) (haf : a f ≤ -b)
    (D : State × ℝ → Prop) (hD : ∀ st, D st → domain f l st.1) :
    Ensures (evolve (motion f l a, TimeRefinesEvent.time) D)
      (fun st : State × ℝ => eventRegion b B f l st.1)
      (fun st : State × ℝ => eventRegion b B f l st.1) := by
  apply dIge (ode := (motion f l a, TimeRefinesEvent.time)) (domain := D)
    (pre := fun st : State × ℝ => eventRegion b B f l st.1)
    (fun (s, _) => margin b B f l s)
    (fun ((_, v), _) => 2 * b * v l * (B + a l) - 2 * B * v f * (b + a f))
  · exact margin_hasPrime b B f l a D
  · exact fun _ h => h
  · intro st h
    have hv := hD st h
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity) hv.1) (by linarith)).trans
      (mul_nonneg (mul_nonneg (by positivity) hv.2) (by linarith)))

/-- The FM11 margin reserves enough distance for the remaining reaction time. -/
def response (A b B ε : ℝ) (f l : Car) (st : State × ℝ) : ℝ :=
  margin b B f l st.1 -
    B * (A + b) * (A * (ε - st.2) ^ 2 + 2 * (ε - st.2) * st.1.2 f)

private theorem response_initial (A b B ε : ℝ) (hb : 0 < b) (hB : 0 < B)
    (f l : Car) (s : State) :
    0 < response A b B ε f l (s, 0) ↔ Safe_ε A b B ε s.1 s.2 f l := by
  have heq : response A b B ε f l (s, 0) = 2 * b * B *
      ((s.1 l + s.2 l ^ 2 / (2 * B)) -
        (s.1 f + s.2 f ^ 2 / (2 * b) +
          (A / b + 1) * (A / 2 * ε ^ 2 + ε * s.2 f))) := by
    dsimp [response, margin]
    field_simp
    ring
  rw [heq, mul_pos_iff_of_pos_left (show 0 < 2 * b * B by positivity), sub_pos]

private theorem response_hasPrime (A b B ε : ℝ) (f l : Car) (a : Control)
    (D : State × ℝ → Prop) :
    HasPrime (Evolvable.denotation (motion f l a, TimeRefinesEvent.time)) D
      (response A b B ε f l)
      (fun ((_, v), t) => 2 * b * v l * (B + a l) +
        2 * B * (A - a f) * (v f + (A + b) * (ε - t))) := by
  ode_deriv [response, margin, motion, TimeRefinesEvent.time]

private theorem response_le_margin (A b B ε : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hB : 0 < B) (f l : Car) (st : State × ℝ)
    (hD : domain f l st.1) (ht : st.2 ≤ ε) :
    response A b B ε f l st ≤ margin b B f l st.1 := by
  have hvf : 0 ≤ st.1.2 f := hD.1
  have hremaining : 0 ≤ ε - st.2 := sub_nonneg.mpr ht
  exact sub_le_self _ (by positivity)

private theorem response_preserves (A b B ε : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hB : 0 < B) (f l : Car) (a : Control) (hal : -B ≤ a l) (haf : a f ≤ A) :
    Ensures (evolve (motion f l a, TimeRefinesEvent.time)
      (fun (s, t) => t ≤ ε ∧ domain f l s))
      (fun st : State × ℝ => 0 < response A b B ε f l st)
      (fun st : State × ℝ => eventRegion b B f l st.1) := by
  have hresponse : Ensures (evolve (motion f l a, TimeRefinesEvent.time)
      (fun (s, t) => t ≤ ε ∧ domain f l s))
      (fun st : State × ℝ => 0 < response A b B ε f l st)
      (fun st : State × ℝ => 0 < response A b B ε f l st) := by
    apply dIgt (ode := (motion f l a, TimeRefinesEvent.time))
      (domain := fun (s, t) => t ≤ ε ∧ domain f l s)
      (response A b B ε f l)
      (fun ((_, v), t) => 2 * b * v l * (B + a l) +
        2 * B * (A - a f) * (v f + (A + b) * (ε - t)))
    · exact response_hasPrime A b B ε f l a _
    · exact fun _ h => h
    · intro st h
      exact add_nonneg
        (mul_nonneg (mul_nonneg (by positivity) h.2.2) (by linarith))
        (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr haf))
          (add_nonneg h.2.1
            (mul_nonneg (by positivity) (sub_nonneg.mpr h.1))))
  intro initial hpre final hfinal
  have hmargin := hresponse initial hpre final hfinal
  have hD := SemanticODE.evolveSemantic_domain_at_end
    (Evolvable.denotation (motion f l a, TimeRefinesEvent.time)) _ hfinal
  exact hmargin.le.trans (response_le_margin A b B ε hA hb hB f l final hD.2 hD.1)

private theorem event_dynamics_preserves (b B : ℝ) (hb : 0 < b) (hbB : b ≤ B)
    (f l : Car) (s : State) (a : Control) (hE : eventRegion b B f l s)
    (hal : -B ≤ a l) (hchoice : a f ≤ -b ∨ 0 < margin b B f l s) :
    ∀ final ∈ SetM.run (TimeRefinesEvent.dynEv (motion f l)
      (eventRegion b B f l) (complementRegion b B f l) (domain f l) s a),
      domain f l final.1 ∧ eventRegion b B f l final.1 := by
  intro final hfinal
  simp only [TimeRefinesEvent.dynEv, Prod.mk.eta, bind_pure] at hfinal
  rcases hfinal with hinside | houtside
  · have hD := SemanticODE.evolveSemantic_domain_at_end
      (Evolvable.denotation (motion f l a, TimeRefinesEvent.time)) _ hinside
    exact ⟨hD.2, hD.1⟩
  · have hD := SemanticODE.evolveSemantic_domain_at_end
      (Evolvable.denotation (motion f l a, TimeRefinesEvent.time)) _ houtside
    refine ⟨hD.2, ?_⟩
    rcases hchoice with hbrake | hpositive
    · exact braking_preserves b B hb (hb.trans_le hbB) f l a hal hbrake
        (fun (s, _) => complementRegion b B f l s ∧ domain f l s)
        (fun _ h => h.2) (s, 0) hE final houtside
    · change final ∈ ⋃ duration ∈ {duration : ℝ | 0 ≤ duration},
        ⋃ path ∈ {path : ℝ → State × ℝ |
          IsEvolution path (Evolvable.denotation (motion f l a, TimeRefinesEvent.time))
            (fun (s, _) => complementRegion b B f l s ∧ domain f l s) (s, 0) duration},
          {path duration} at houtside
      simp only [Set.mem_iUnion, Set.mem_singleton_iff] at houtside
      obtain ⟨duration, hduration, path, hevo, _⟩ := houtside
      have hstart := hevo.2.1 0 ⟨le_rfl, hduration⟩
      rw [hevo.1] at hstart
      exact False.elim ((not_le_of_gt hpositive) hstart.1)

private theorem ctrl_mem (c : Control) (guard : State → Control → Prop)
    (s : State) (a : Control)
    (ha : a ∈ SetM.run (TimeRefinesEvent.ctrl c guard s)) : a = c ∨ guard s a := by
  rcases ha with hfixed | hguard
  · exact Or.inl (Set.mem_singleton_iff.mp hfixed)
  · change a ∈ ⋃ u ∈ (Set.univ : Set Control),
      ⋃ _ ∈ ({w : Unit | guard s u} : Set Unit), ({u} : Set Control) at hguard
    simp only [Set.mem_iUnion, Set.mem_univ, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, exists_prop, true_and] at hguard
    obtain ⟨u, _, hguard, rfl⟩ := hguard
    exact Or.inr hguard

/-- The event system preserves its stopping-distance region and velocity domain. -/
theorem eventLLC_invariant (A b B : ℝ) (hb : 0 < b) (hbB : b ≤ B) (f l : Car) :
    Ensures (eventLLC A b B f l)
      (fun (s, _, _) => domain f l s ∧ eventRegion b B f l s)
      (fun (s, _, _) => domain f l s ∧ eventRegion b B f l s) := by
  intro initial hpre
  rcases initial with ⟨s, a, t⟩
  change wp (eventLLC A b B f l s a t)
    (fun (s, _, _) => domain f l s ∧ eventRegion b B f l s) estack⟨⟩
  unfold eventLLC TimeRefinesEvent.eventProg
  vcgen (errorOnMissingSpec := false) invariants
    | inv1 => fun _pref _suff (s, _, _) => domain f l s ∧ eventRegion b B f l s
  · exact hpre
  · assumption
  · rename_i xi vi ai ti hinv
    intro a' ha' result hresult
    change result ∈ ⋃ phase ∈ SetM.run
      (TimeRefinesEvent.dynEv (motion f l) (eventRegion b B f l)
        (complementRegion b B f l) (domain f l) (xi, vi) a'),
      ({ForInStep.yield (phase.1, a', phase.2)} : Set (ForInStep (State × Control × ℝ)))
      at hresult
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hresult
    obtain ⟨phase, hphase, rfl⟩ := hresult
    have hcontrol := ctrl_mem (evade B) (eventGuard A b B f l) (xi, vi) a' ha'
    rcases hcontrol with rfl | hguard
    · exact event_dynamics_preserves b B hb hbB f l (xi, vi) (evade B) hinv.2
        (by simp [evade]) (Or.inl (by dsimp [evade]; linarith)) phase hphase
    · exact event_dynamics_preserves b B hb hbB f l (xi, vi) a' hinv.2
        hguard.1.2.2.1 hguard.2 phase hphase

/-- Time-triggered LLC refines event-triggered LLC. All three concrete refinement
obligations and the event-system invariant are discharged here. -/
theorem timeLLC_refines_eventLLC (A b B ε : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hbB : b ≤ B) (hε : 0 < ε) (f l : Car) :
    Refines (timeLLC A b B ε f l) (eventLLC A b B f l)
      (fun (s, _, _) => domain f l s ∧ eventRegion b B f l s) := by
  apply TimeRefinesEvent.timeProg_refines_eventProg
    (Γ := domain f l) (eventLLC_invariant A b B hb hbB f l)
  · intro s a hD _ hguard
    refine ⟨hguard.1, ?_⟩
    rcases hguard.2 with hbrake | hsafe
    · exact Or.inl (by linarith)
    · have hresponse := (response_initial A b B ε hb (hb.trans_le hbB) f l s).mpr hsafe
      exact Or.inr (hresponse.trans_le
        (response_le_margin A b B ε hA hb (hb.trans_le hbB) f l (s, 0) hD hε.le))
  · rintro s _ hE ⟨initial, t⟩ ⟨rfl, rfl⟩ final hfinal
    exact braking_preserves b B hb (hb.trans_le hbB) f l (evade B)
      (by simp [evade]) (by dsimp [evade]; linarith)
      (fun (s, t) => t ≤ ε ∧ domain f l s) (fun _ h => h.2)
      (initial, 0) hE final hfinal
  · rintro s a _ hE hguard ⟨initial, t⟩ ⟨rfl, rfl⟩ final hfinal
    rcases hguard.2 with hbrake | hsafe
    · exact braking_preserves b B hb (hb.trans_le hbB) f l a hguard.1.2.2.1
        (by linarith) (fun (s, t) => t ≤ ε ∧ domain f l s) (fun _ h => h.2)
        (initial, 0) hE final hfinal
    · exact response_preserves A b B ε hA hb (hb.trans_le hbB) f l a
        hguard.1.2.2.1 hguard.1.2.1 (initial, 0)
        ((response_initial A b B ε hb (hb.trans_le hbB) f l initial).mpr hsafe)
        final hfinal

end FM11.LLCRefinement
