import CPSLib.Examples.FM11.Direct.Model
import CPSLib.Examples.FM11.Structured.Proof

/-!
# Highway Car Control Case Study (FM11): the local lane control model is FM11's program

The model `Structured.llc` and FM11's program `Direct.llc` have the same plant, controller and
period. `llc_outputs_eq_fm11` shows that their runs agree: `(x', v')` is an output of
`Direct.llc` iff some run of the model from the same start ends with positions `x'` and
velocities `v'`. So the verified claim `Structured.llc_verified` is about FM11's Model 1.
-/

noncomputable section

open CPSLib

namespace FM11.Structured

open Direct (xva motion time domain dyn)

/-! ## The model is FM11's program

Both programs are loops of one cycle. FM11's controllers decide the accelerations of the two cars
independently of the previous command, and FM11's flow keeps them constant (`a' = 0`), which is
the model's fixed command; the other cars are unconstrained in both. So the cycles correspond,
and so do the runs. -/

/-- The two formulations write FM11's controllers each in their own file; they are the same. -/
theorem direct_l_ctrl : @Direct.l_ctrl = @l_ctrl := rfl

theorem direct_f_ctrl : @Direct.f_ctrl = @f_ctrl := rfl

/-! ## What the controllers may command

The correspondence of the cycles needs exactly what FM11's controllers may command. -/

/-- What FM11's leader controller may command. -/
theorem mem_l_ctrl {A B : ℝ} {l : Car} {a a' : Car → ℝ} :
    a' ∈ SetM.run (l_ctrl A B l a) ↔
      ∃ al, (-B ≤ al ∧ al ≤ A) ∧ a' = Function.update a l al := by
  simp only [l_ctrl, mem_run_bind, mem_run_choose, true_and, mem_run_ite, mem_run_pure,
    mem_run_abort, false_and, exists_false, and_false, or_false]

/-- What FM11's follower controller may command: brake, accelerate behind `Safe_ε`, or stay
stopped. -/
theorem mem_f_ctrl {A b B ε : ℝ} {f l : Car} {x v a a' : Car → ℝ} :
    a' ∈ SetM.run (f_ctrl A b B ε f l x v a) ↔
      (∃ af, (-B ≤ af ∧ af ≤ -b) ∧ a' = Function.update a f af) ∨
      (Safe_ε A b B ε x v f l ∧ ∃ af, (-B ≤ af ∧ af ≤ A) ∧ a' = Function.update a f af) ∨
      (v f = 0 ∧ a' = Function.update a f 0) := by
  simp only [f_ctrl, mem_run_orElse, mem_run_bind, mem_run_choose, true_and, mem_run_ite,
    mem_run_pure, mem_run_abort, false_and, exists_false, and_false, or_false]

/-- What the model's controller may command: the leader picks `al ∈ [-B, A]`, then the follower
brakes, accelerates behind `Safe_ε`, or stays stopped. -/
theorem mem_controller {A b B : ℝ} {ε : PosReal} {hA : 0 ≤ A} {hb : 0 < b} {hbB : b ≤ B}
    {f l : Car} {u x v a : Car → ℝ} {t : ℝ} :
    a ∈ SetM.run ((llc A b B ε hA hb hbB f l).controller () u (x, v) t) ↔
      ∃ al, (-B ≤ al ∧ al ≤ A) ∧
        a ∈ SetM.run (f_ctrl A b B ε f l x v (Function.update u l al)) := by
  change a ∈ SetM.run (do
    let a ← l_ctrl A B l u
    f_ctrl A b B ε f l x v a) ↔ _
  simp only [mem_run_bind, mem_l_ctrl]
  constructor
  · rintro ⟨_, ⟨al, hal, rfl⟩, ha⟩
    exact ⟨al, hal, ha⟩
  · rintro ⟨al, hal, ha⟩
    exact ⟨_, ⟨al, hal, rfl⟩, ha⟩


/-- One cycle of FM11's loop, on its triple of positions, velocities and accelerations. -/
def fm11Step (A b B ε : ℝ) (f l : Car) (r : xva) : SetM xva := do
  let a ← l_ctrl A B l r.2.2
  let a ← f_ctrl A b B ε f l r.1 r.2.1 a
  dyn ε {f, l} r.1 r.2.1 a

theorem fm11_llc_eq (A b B ε : ℝ) (f l : Car) (x v a : Car → ℝ) :
    Direct.llc A b B ε f l x v a = (do
      let n ← choose ℕ
      let r ← repeatStep (fm11Step A b B ε f l) n (x, v, a)
      return ({ x := r.1, v := r.2.1 } : Direct.LaneResult)) := by
  unfold Direct.llc
  simp only [← forIn_range_repeat]
  congr 1
  funext n
  congr 1
  congr 1
  funext _ r
  simp only [fm11Step, bind_assoc, direct_l_ctrl, direct_f_ctrl]

theorem llc_program_eq (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (f l : Car) (x : Config Unit Accel OdeSt) :
    (llc A b B ε hA hb hbB f l).program x = (do
      let n ← choose ℕ
      repeatStep (llc A b B ε hA hb hbB f l).step n x) := by
  rw [HybridModel.program_eq]
  unfold HybridModel.iterate
  simp only [bind_pure, forIn_range_repeat]

/-- FM11's follower controller decides the follower's acceleration independently of the
previous command. -/
theorem f_ctrl_rebase {A b B ε : ℝ} {f l : Car} {x v a a' : Car → ℝ}
    (h : a' ∈ SetM.run (f_ctrl A b B ε f l x v a)) :
    ∃ af, a' = Function.update a f af ∧
      ∀ a₀, Function.update a₀ f af ∈ SetM.run (f_ctrl A b B ε f l x v a₀) := by
  rcases mem_f_ctrl.mp h with ⟨af, haf, rfl⟩ | ⟨hs, af, haf, rfl⟩ | ⟨hs, rfl⟩
  · exact ⟨af, rfl, fun _ => mem_f_ctrl.mpr (Or.inl ⟨af, haf, rfl⟩)⟩
  · exact ⟨af, rfl, fun _ => mem_f_ctrl.mpr (Or.inr (Or.inl ⟨hs, af, haf, rfl⟩))⟩
  · exact ⟨0, rfl, fun _ => mem_f_ctrl.mpr (Or.inr (Or.inr ⟨hs, rfl⟩))⟩

/-- After both controllers, the accelerations of the two cars do not depend on the previous
command. -/
theorem update_agree {f l : Car} (p q : Car → ℝ) (al af : ℝ) :
    ∀ i ∈ ({f, l} : Set Car), Function.update (Function.update p l al) f af i =
      Function.update (Function.update q l al) f af i := by
  intro i hi
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl <;> simp [Function.update_apply]

/-- A function with zero derivative on `[0, d]` is constant there. -/
theorem const_of_deriv_zero {g : ℝ → ℝ} {d : ℝ}
    (h : ∀ τ ∈ Set.Icc 0 d, HasDerivWithinAt g 0 (Set.Icc 0 d) τ) :
    ∀ τ ∈ Set.Icc 0 d, g τ = g 0 := fun τ hτ =>
  constant_of_zero_derivative g τ hτ.1 fun s hs =>
    (h s ⟨hs.1, hs.2.trans hτ.2⟩).mono (Set.Icc_subset_Icc le_rfl hτ.2)

/-- An evolution of FM11's `dyn` is one of the model's flow, under any command that agrees with
FM11's accelerations on the two cars. -/
theorem evolution_of_fm11 {ε : PosReal} {f l : Car} {x v a : Car → ℝ} {c : Accel}
    (hc : ∀ i ∈ ({f, l} : Set Car), a i = c i) {traj : ℝ → xva × ℝ} {d : ℝ}
    (h : IsEvolution traj (Evolvable.denotation (motion {f, l}, time)) (domain ε {f, l})
      ((x, v, a), 0) d) :
    IsEvolution (fun τ => (((traj τ).1.1, (traj τ).1.2.1), (traj τ).2))
      (Evolvable.denotation ((llcPlant f l).dynamics () c, timeODE))
      (fun (s, τ) => τ ≤ (ε : ℝ) ∧ (llcPlant f l).domain () s) ((x, v), 0) d := by
  obtain ⟨hInit, hDom, hOde, hTime⟩ := h
  have hcars : ((({f, l} : Finset Car)) : Set Car) = {f, l} := Finset.coe_pair
  have hmem : ∀ i ∈ ({f, l} : Set Car), i ∈ (motion {f, l}, time).1.1 := fun i hi => by
    change i ∈ ((({f, l} : Finset Car)) : Set Car)
    rw [hcars]
    exact hi
  refine ⟨by simp only [hInit], fun τ hτ => ?_, fun τ hτ => ?_, hTime⟩
  · obtain ⟨hv, hle⟩ := hDom τ hτ
    exact ⟨hle, hv f (by simp), hv l (by simp)⟩
  · obtain ⟨hx, hv, ha⟩ := hOde τ hτ
    refine ⟨fun i hi => hx i (hmem i hi), fun i hi => ?_⟩
    have hConst := const_of_deriv_zero (g := fun τ => (traj τ).1.2.2 i)
      (fun s hs => (hOde s hs).2.2 i (hmem i hi)) τ hτ
    have h0 : (traj 0).1.2.2 i = a i := by rw [hInit]
    have := hv i (hmem i hi)
    simp only [motion, llcPlant] at hConst this ⊢
    rw [hConst, h0, hc i hi] at this
    exact this

/-- A flow of the model is an evolution of FM11's `dyn` with the accelerations kept constant. -/
theorem evolution_to_fm11 {ε : PosReal} {f l : Car} {x v a : Car → ℝ} {c : Accel}
    (hc : ∀ i ∈ ({f, l} : Set Car), a i = c i) {traj : ℝ → OdeSt × ℝ} {d : ℝ}
    (h : IsEvolution traj (Evolvable.denotation ((llcPlant f l).dynamics () c, timeODE))
      (fun (s, τ) => τ ≤ (ε : ℝ) ∧ (llcPlant f l).domain () s) ((x, v), 0) d) :
    IsEvolution (fun τ => (((traj τ).1.1, (traj τ).1.2, a), (traj τ).2))
      (Evolvable.denotation (motion {f, l}, time)) (domain ε {f, l}) ((x, v, a), 0) d := by
  obtain ⟨hInit, hDom, hOde, hTime⟩ := h
  have hcars : ((({f, l} : Finset Car)) : Set Car) = {f, l} := Finset.coe_pair
  have hmem : ∀ i, i ∈ (motion {f, l}, time).1.1 → i ∈ ({f, l} : Set Car) := fun i hi => by
    have hi' : i ∈ ((({f, l} : Finset Car)) : Set Car) := hi
    rwa [hcars] at hi'
  refine ⟨by simp only [hInit], fun τ hτ => ?_, fun τ hτ => ?_, hTime⟩
  · obtain ⟨hle, hvf, hvl⟩ := hDom τ hτ
    refine ⟨fun i hi => ?_, hle⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hvf
    · exact hvl
  · obtain ⟨hx, hv⟩ := hOde τ hτ
    refine ⟨fun i hi => hx i (hmem i hi), fun i hi => ?_, fun i _ => hasDerivWithinAt_const _ _ _⟩
    have hi := hmem i hi
    have := hv i hi
    simp only [motion, llcPlant] at this ⊢
    rw [hc i hi]
    exact this

/-- A cycle of FM11's loop is a cycle of the model with the same positions and velocities. -/
theorem step_of_fm11 {A b B : ℝ} {ε : PosReal} {hA : 0 ≤ A} {hb : 0 < b} {hbB : b ≤ B}
    {f l : Car} {r r' : xva} {y : Config Unit Accel OdeSt}
    (hR : r.1 = y.state.1 ∧ r.2.1 = y.state.2) (h : r' ∈ SetM.run (fm11Step A b B ε f l r)) :
    ∃ y' ∈ SetM.run ((llc A b B ε hA hb hbB f l).step y),
      r'.1 = y'.state.1 ∧ r'.2.1 = y'.state.2 := by
  obtain ⟨⟨⟩, u, ⟨xs, vs⟩, t⟩ := y
  obtain ⟨x, v, a⟩ := r
  obtain ⟨rfl, rfl⟩ := hR
  simp only [fm11Step, dyn, mem_run_bind] at h
  obtain ⟨a1, ha1, a2, ha2, ⟨⟨xe, ve, ae⟩, te⟩, hp, hr'⟩ := h
  obtain ⟨al, hal, rfl⟩ := mem_l_ctrl.mp ha1
  obtain ⟨af, rfl, hRebase⟩ := f_ctrl_rebase ha2
  obtain ⟨d, hd, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp hp
  have hFlow := evolution_of_fm11 (ε := ε) (update_agree a u al af) hEvol
  obtain rfl : r' = (xe, ve, ae) := hr'
  refine ⟨⟨(), Function.update (Function.update u l al) f af, (xe, ve), t + te⟩, ?_, rfl, rfl⟩
  refine (llc A b B ε hA hb hbB f l).mem_step_of_flow (k := ()) rfl
    (mem_controller.mpr ⟨al, hal, hRebase _⟩) ?_
  rw [SimpleTimeTriggeredModel.flow_def]
  exact (mem_evolve_iff _ _ _ _).mpr ⟨d, hd, _, hFlow, by simp only [hEnd]⟩

/-- A cycle of the model is a cycle of FM11's loop with the same positions and velocities. -/
theorem fm11_of_step {A b B : ℝ} {ε : PosReal} {hA : 0 ≤ A} {hb : 0 < b} {hbB : b ≤ B}
    {f l : Car} {r : xva} {y y' : Config Unit Accel OdeSt}
    (hR : r.1 = y.state.1 ∧ r.2.1 = y.state.2)
    (h : y' ∈ SetM.run ((llc A b B ε hA hb hbB f l).step y)) :
    ∃ r' ∈ SetM.run (fm11Step A b B ε f l r), r'.1 = y'.state.1 ∧ r'.2.1 = y'.state.2 := by
  obtain ⟨⟨⟩, u, ⟨xs, vs⟩, t⟩ := y
  obtain ⟨x, v, a⟩ := r
  obtain ⟨rfl, rfl⟩ := hR
  rw [HybridModel.mem_step_iff_of_no_interrupt _ rfl] at h
  obtain ⟨⟨⟩, -, c, hc, ⟨xe, ve⟩, de, hs, rfl⟩ := h
  rw [SimpleTimeTriggeredModel.flow_def] at hs
  obtain ⟨al, hal, hc'⟩ := mem_controller.mp hc
  obtain ⟨af, rfl, hRebase⟩ := f_ctrl_rebase hc'
  obtain ⟨d, hd, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp hs
  have hFm := evolution_to_fm11 (ε := ε) (update_agree a u al af) hEvol
  refine ⟨((traj d).1.1, (traj d).1.2, Function.update (Function.update a l al) f af), ?_, ?_⟩
  · simp only [fm11Step, dyn, mem_run_bind]
    exact ⟨_, mem_l_ctrl.mpr ⟨al, hal, rfl⟩, _, hRebase _, _,
      (mem_evolve_iff _ _ _ _).mpr ⟨d, hd, _, hFm, rfl⟩, rfl⟩
  · simp [hEnd]

/-- Any number of cycles of FM11's loop are as many cycles of the model. -/
theorem repeat_of_fm11 {A b B : ℝ} {ε : PosReal} {hA : 0 ≤ A} {hb : 0 < b} {hbB : b ≤ B}
    {f l : Car} : ∀ (n : ℕ) (r : xva) (y : Config Unit Accel OdeSt),
      r.1 = y.state.1 ∧ r.2.1 = y.state.2 →
      ∀ r' ∈ SetM.run (repeatStep (fm11Step A b B ε f l) n r),
        ∃ y' ∈ SetM.run (repeatStep (llc A b B ε hA hb hbB f l).step n y),
          r'.1 = y'.state.1 ∧ r'.2.1 = y'.state.2
  | 0, r, y, hR, r', h => ⟨y, Set.mem_singleton y, by rw [Set.mem_singleton_iff.mp h]; exact hR⟩
  | n + 1, r, y, hR, r', h => by
    simp only [repeatStep, mem_run_bind] at h
    obtain ⟨r₁, h₁, h₂⟩ := h
    obtain ⟨y₁, hy₁, hR₁⟩ := step_of_fm11 hR h₁
    obtain ⟨y', hy', hR'⟩ := repeat_of_fm11 n r₁ y₁ hR₁ r' h₂
    exact ⟨y', by simp only [repeatStep, mem_run_bind]; exact ⟨y₁, hy₁, hy'⟩, hR'⟩

/-- Any number of cycles of the model are as many cycles of FM11's loop. -/
theorem fm11_of_repeat {A b B : ℝ} {ε : PosReal} {hA : 0 ≤ A} {hb : 0 < b} {hbB : b ≤ B}
    {f l : Car} : ∀ (n : ℕ) (r : xva) (y : Config Unit Accel OdeSt),
      r.1 = y.state.1 ∧ r.2.1 = y.state.2 →
      ∀ y' ∈ SetM.run (repeatStep (llc A b B ε hA hb hbB f l).step n y),
        ∃ r' ∈ SetM.run (repeatStep (fm11Step A b B ε f l) n r),
          r'.1 = y'.state.1 ∧ r'.2.1 = y'.state.2
  | 0, r, y, hR, y', h => ⟨r, Set.mem_singleton r, by rw [Set.mem_singleton_iff.mp h]; exact hR⟩
  | n + 1, r, y, hR, y', h => by
    simp only [repeatStep, mem_run_bind] at h
    obtain ⟨y₁, h₁, h₂⟩ := h
    obtain ⟨r₁, hr₁, hR₁⟩ := fm11_of_step hR h₁
    obtain ⟨r', hr', hR'⟩ := fm11_of_repeat n r₁ y₁ hR₁ y' h₂
    exact ⟨r', by simp only [repeatStep, mem_run_bind]; exact ⟨r₁, hr₁, hr'⟩, hR'⟩

/-- The model's runs give exactly FM11's outputs: `(x', v')` is an output of `Direct.llc` started
from positions `x`, velocities `v` and accelerations `a` iff some run of the model started there
ends with positions `x'` and velocities `v'`. -/
theorem llc_outputs_eq_fm11 (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (f l : Car) (x v a : Car → ℝ) (t : ℝ) (x' v' : Car → ℝ) :
    { x := x', v := v' } ∈ SetM.run (Direct.llc A b B ε f l x v a) ↔
      ∃ y ∈ SetM.run ((llc A b B ε hA hb hbB f l).program ⟨(), a, (x, v), t⟩),
        y.state = (x', v') := by
  rw [fm11_llc_eq, llc_program_eq]
  simp only [mem_run_bind, mem_run_choose, true_and, mem_run_pure, Direct.LaneResult.mk.injEq]
  constructor
  · rintro ⟨n, r', hr', rfl, rfl⟩
    obtain ⟨y', hy', h₁, h₂⟩ := repeat_of_fm11 n (x, v, a) ⟨(), a, (x, v), t⟩ ⟨rfl, rfl⟩ r' hr'
    exact ⟨y', ⟨n, hy'⟩, Prod.ext h₁.symm h₂.symm⟩
  · rintro ⟨y', ⟨n, hy'⟩, hState⟩
    obtain ⟨r', hr', h₁, h₂⟩ := fm11_of_repeat n (x, v, a) ⟨(), a, (x, v), t⟩ ⟨rfl, rfl⟩ y' hy'
    exact ⟨n, r', hr', by rw [h₁, hState], by rw [h₂, hState]⟩

end FM11.Structured
