import ConditionalPairs

/-! ### PairMotion -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Y A Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Z]

/-- Markov transport on a visible state and a pair of hidden samples. The
transition law can depend on the state but must not depend on either sample. -/
structure Motion (Y A Z : Type*) [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Z] where
  law : Kernel Y A
  markov : IsMarkovKernel law
  push : Y × A → Y
  push_meas : Measurable push
  move : (Y × A) × Z → Z
  move_meas : Measurable move

namespace Motion

attribute [instance] markov
attribute [fun_prop] push_meas move_meas

variable (L : Motion Y A Z) {c d : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

def carry (p : Y × A) (z : Z × Z) : Y × (Z × Z) :=
  (L.push p, L.move (p,z.1), L.move (p,z.2))

@[fun_prop] lemma measurable_carry :
    Measurable (fun t : (Y × A) × (Z × Z) ↦ L.carry t.1 t.2) := by
  unfold carry
  fun_prop

def step (c : Y × (Z × Z) → ℝ≥0∞) (u : Y × (Z × Z)) :=
  ∫⁻ a, c (L.carry (u.1,a) u.2) ∂L.law u.1

@[fun_prop] lemma measurable_step (hc : Measurable c) : Measurable (L.step c) := by
  let R : Kernel (Y × (Z × Z)) A := L.law.comap Prod.fst measurable_fst
  exact Measurable.lintegral_kernel_prod_right (κ := R)
    (f := fun p a ↦ c (L.carry (p.1,a) p.2)) (by unfold Function.uncurry carry; fun_prop)

lemma step_le (hc : ∀ z, c z ≤ M) (u : Y × (Z × Z)) : L.step c u ≤ M := by
  have h : ∀ a, c (L.carry (u.1,a) u.2) ≤ M := fun _ ↦ hc _
  exact (lintegral_mono h).trans (by simp)

lemma step_add (hc : Measurable c) :
    L.step (c + d) = L.step c + L.step d := by
  funext u
  exact lintegral_add_left (show Measurable (fun a ↦ c (L.carry (u.1,a) u.2)) by
    unfold carry; fun_prop) _

end Motion
end PairCost

end FlagRecovery.Decoder
end

/-! ### PairPush -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost.Motion

variable {Y A Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Z]
    {c : Y × (Z × Z) → ℝ≥0∞}
    (L : Motion Y A Z)

def pushed (Q : Kernel Y Z) (c : Y × (Z × Z) → ℝ≥0∞) (p : Y × A) :=
  cross (Q p.1) (Q p.1) (fun z ↦ c (L.carry p z))

@[fun_prop] lemma measurable_pushed (Q : Kernel Y Z) [IsMarkovKernel Q]
    (hc : Measurable c) : Measurable (L.pushed Q c) := by
  let R : Kernel (Y × A) Z := Q.comap Prod.fst measurable_fst
  exact measurable_atCost (P := R) (Q := R) (hc.comp L.measurable_carry)

lemma moved (Q : Kernel Y Z) [IsMarkovKernel Q] (hc : Measurable c)
    (p : Y × A) :
    let R := (Q p.1).map (fun z ↦ L.move (p,z))
    cross R R (fun z ↦ c (L.push p, z)) = L.pushed Q c p := by
  have hm : Measurable (fun z ↦ L.move (p,z)) := L.move_meas.comp measurable_prodMk_left
  have hv : Measurable (fun z ↦ c (L.push p,z)) := hc.comp measurable_prodMk_left
  dsimp only
  rw [cross, Measure.map_prod_map _ _ hm hm, lintegral_map hv (hm.prodMap hm)]
  rfl

lemma integrate_pushed (ν : Measure Y) [IsFiniteMeasure ν] (Q : Kernel Y Z)
    [IsMarkovKernel Q] (hc : Measurable c) :
    (∫⁻ p, L.pushed Q c p ∂ν ⊗ₘ L.law) = compare ν Q Q (L.step c) := by
  rw [Measure.lintegral_compProd (L.measurable_pushed Q hc)]
  apply lintegral_congr
  intro y
  let F := fun p : A × (Z × Z) ↦ c (L.carry (y,p.1) p.2)
  have hF : Measurable F := by unfold F carry; fun_prop
  have hl := lintegral_prod (μ := L.law y) (ν := (Q y).prod (Q y)) F hF.aemeasurable
  exact hl.symm.trans (lintegral_prod_symm F hF.aemeasurable)

end PairCost.Motion

end FlagRecovery.Decoder
end

/-! ### PairTransport -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z} {a : Ω → A}
    {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

/-- A realization on a stationary source. The letter is sampled conditionally
on the shifted visible state, allowing the past to enter through this state.
Only the visible update needs a measurable inverse on the realized triples. -/
structure Realizes (L : Motion Y A Z) (μ : Measure Ω) (v : Ω → Y)
    (a : Ω → A) (g : Ω → Z) (T : Ω → Ω) : Prop where
  visible : Measurable v
  letter : Measurable a
  target : Measurable g
  shift : Measurable T
  fresh : (μ.map fun x ↦ (T x, a x)) = μ ⊗ₘ L.law.comap v visible
  forward : ∀ᵐ x ∂μ, v x = L.push (v (T x), a x)
  carry : ∀ᵐ x ∂μ, L.move ((v (T x), a x),g (T x)) = g x
  backward : ∃ f : Y × A → Y, Measurable f ∧ ∀ᵐ x ∂μ, v (T x) = f (v x,a x)

namespace Realizes

variable {T : Ω → Ω} {L : Motion Y A Z}

omit [StandardBorelSpace Z] [Nonempty Z] in
theorem shifted (R : Realizes L μ v a g T) :
    (μ.map fun x ↦ (v (T x),a x)) = μ.map v ⊗ₘ L.law := by
  have h := change_record μ L.law R.visible
  rw [← R.fresh, Measure.map_map (by have := R.visible; fun_prop)
    (R.shift.prodMk R.letter)] at h
  exact h

theorem transport (R : Realizes L μ v a g T) (hc : Measurable c) :
    dispersion μ (fun x ↦ (v x,a x)) g (liftCost Prod.fst c) =
    dispersion μ v g (L.step c) := by
  obtain ⟨f, hf, hb⟩ := R.backward
  let D : Record μ v T a := ⟨R.visible, R.shift, R.letter,
    ⟨L.law, L.markov, R.visible, R.fresh⟩, L.push, L.push_meas, R.forward, f, hf, hb⟩
  let Q := posterior μ v g
  let P := posterior μ (fun x ↦ (v x,a x)) g
  have h := pair_update D R.target L.move_meas R.carry
  refine Eq.trans ?_ (L.integrate_pushed (μ.map v) Q hc)
  rw [← R.shifted, lintegral_map (L.measurable_pushed Q hc)
    (show Measurable (fun x ↦ (v (T x),a x)) from (R.visible.comp R.shift).prodMk R.letter)]
  unfold dispersion compare
  rw [lintegral_map (measurable_atCost (P := P) (Q := P)
    (measurable_liftCost measurable_fst hc)) (R.visible.prodMk R.letter)]
  apply lintegral_congr_ae
  filter_upwards [h, R.forward] with x hx hv
  change cross (P (v x,a x)) (P (v x,a x)) (fun z ↦ c (v x,z)) = _
  have hx' : P (v x,a x) = _ := hx
  rw [hx', hv]
  exact L.moved Q hc (v (T x),a x)

end Realizes
end PairCost

end FlagRecovery.Decoder
end

/-! ### PairPotential -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost.Motion

variable {Y A Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Z]
    {c : Y × (Z × Z) → ℝ≥0∞} (L : Motion Y A Z)

def cost (c : Y × (Z × Z) → ℝ≥0∞) : ℕ → Y × (Z × Z) → ℝ≥0∞
  | 0 => c
  | n+1 => L.step (cost c n)

def potential (c : Y × (Z × Z) → ℝ≥0∞) : ℕ → Y × (Z × Z) → ℝ≥0∞
  | 0 => 0
  | n+1 => potential c n + L.cost c n

@[fun_prop] lemma measurable_cost (hc : Measurable c) (n : ℕ) :
    Measurable (L.cost c n) := by
  induction n with
  | zero => exact hc
  | succ n ih => exact L.measurable_step ih

@[fun_prop] lemma measurable_potential (hc : Measurable c) (n : ℕ) :
    Measurable (L.potential c n) := by
  induction n with
  | zero => exact measurable_zero
  | succ n ih => exact ih.add (L.measurable_cost hc n)

lemma potential_sum (c : Y × (Z × Z) → ℝ≥0∞) (n : ℕ) (u : Y × (Z × Z)) :
    L.potential c n u = ∑ i ∈ Finset.range n, L.cost c i u := by
  induction n with
  | zero => simp [potential]
  | succ n ih => rw [potential, Pi.add_apply, ih, Finset.sum_range_succ]

lemma telescope (hc : Measurable c) (n : ℕ) :
    c + L.step (L.potential c n) = L.potential c n + L.cost c n := by
  induction n with
  | zero =>
    funext u
    simp [step, potential, cost]
  | succ n ih =>
    rw [potential, L.step_add (L.measurable_potential hc n), ← add_assoc, ih, cost]

end PairCost.Motion

end FlagRecovery.Decoder
end

/-! ### PairDissipation -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z} {a : Ω → A}
    {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

lemma dispersion_add {d : Y × (Z × Z) → ℝ≥0∞} (hc : Measurable c) :
    dispersion μ v g (c + d) = dispersion μ v g c + dispersion μ v g d :=
  compare_add hc

lemma dispersion_mono {d : Y × (Z × Z) → ℝ≥0∞} (h : c ≤ d) :
    dispersion μ v g c ≤ dispersion μ v g d :=
  lintegral_mono fun y ↦ lintegral_mono fun z ↦ h (y,z)

namespace Realizes

variable {T : Ω → Ω} {L : Motion Y A Z}

theorem one_step (R : Realizes L μ v a g T) (hc : Measurable c)
    (hl : ∀ z, c z ≤ M) (hM : M ≠ ∞) :
    dispersion μ v g c ≤ dispersion μ v g (L.step c) + M * excess μ v a g ∧
    dispersion μ v g (L.step c) ≤ dispersion μ v g c + M * excess μ v a g := by
  rw [← R.transport hc]
  exact resample μ R.visible R.letter R.target hc hl hM

variable {U r : Y × (Z × Z) → ℝ≥0∞}

/-- A bounded supersolution for the coupled dynamics bounds the actual posterior risk.
In particular, a bounded expected total cost needs no estimate of the mixing time. -/
theorem supersolution (R : Realizes L μ v a g T) (hc : Measurable c) (hU : Measurable U)
    (hUM : ∀ z, U z ≤ M) (hM : M ≠ ∞) (h : c + L.step U ≤ U + r) :
    dispersion μ v g c ≤ dispersion μ v g r + M * excess μ v a g := by
  have hm := dispersion_mono (μ := μ) (v := v) (g := g) h
  rw [dispersion_add hc, dispersion_add hU] at hm
  apply ENNReal.le_of_add_le_add_right
    (ne_top_of_le_ne_top hM (dispersion_le R.visible (L.step_le hUM) μ g))
  refine hm.trans ((add_le_add (R.one_step hU hUM hM).1 le_rfl).trans_eq ?_)
  rw [add_comm _ (dispersion μ v g r), add_assoc, add_comm (dispersion μ v g (L.step U)),
    ← add_assoc]

theorem finite_time (R : Realizes L μ v a g T) (hc : Measurable c)
    (n : ℕ) (hl : ∀ z, L.potential c n z ≤ M) (hM : M ≠ ∞) :
    dispersion μ v g c ≤ dispersion μ v g (L.cost c n) + M * excess μ v a g ∧
    dispersion μ v g (L.cost c n) ≤ dispersion μ v g c + M * excess μ v a g := by
  have hu := L.measurable_potential hc n
  have he := congrArg (dispersion μ v g) (L.telescope hc n)
  rw [dispersion_add hc, dispersion_add hu] at he
  refine ⟨R.supersolution hc hu hl hM (L.telescope hc n).le, ?_⟩
  apply ENNReal.le_of_add_le_add_left
    (ne_top_of_le_ne_top hM (dispersion_le R.visible hl μ g))
  rw [← he]
  refine (add_le_add le_rfl (R.one_step hu hl hM).2).trans_eq ?_
  rw [add_left_comm]

end Realizes
end PairCost

end FlagRecovery.Decoder
end

/-! ### PairTotal -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z} {a : Ω → A}
    {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

variable {T : Ω → Ω} {L : Motion Y A Z}

/-- Sum before taking the supremum. The result does not require summability
of the worst cost at each time. -/
theorem Realizes.total_cost (R : Realizes L μ v a g T) (hc : Measurable c)
    (hl : ∀ u, (∑' i : ℕ, L.cost c i u) ≤ M) (hM : M ≠ ∞) :
    dispersion μ v g c ≤ M * excess μ v a g := by
  let U := fun u ↦ ∑' i : ℕ, L.cost c i u
  have hU : Measurable U := Measurable.ennreal_tsum (L.measurable_cost hc)
  have he : c + L.step U ≤ U + 0 := by
    rw [add_zero]
    intro u
    have hm (i : ℕ) : Measurable (fun a ↦ L.cost c i (L.carry (u.1,a) u.2)) := by
      have hh := L.measurable_cost hc i
      unfold Motion.carry
      fun_prop
    change c u + (∫⁻ a, ∑' i : ℕ, L.cost c i (L.carry (u.1,a) u.2) ∂L.law u.1) ≤ _
    rw [lintegral_tsum (fun i ↦ (hm i).aemeasurable)]
    change c u + (∑' i : ℕ, L.cost c (i+1) u) ≤ ∑' i : ℕ, L.cost c i u
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n ↦ le_iSup_of_le (n+1) ?_
    rw [Finset.sum_range_succ', add_comm]
    exact le_rfl
  have hz : dispersion μ v g 0 = 0 := by
    simp [dispersion, compare, atCost, cross]
  simpa only [hz, zero_add] using R.supersolution hc hU hl hM he

theorem Realizes.geometric (R : Realizes L μ v a g T) (hc : Measurable c)
    {C r : ℝ≥0∞} (hC : C ≠ ∞) (hr : r < 1) (hl : ∀ n u, L.cost c n u ≤ C * r ^ n) :
    dispersion μ v g c ≤ C * (1 - r)⁻¹ * excess μ v a g := by
  apply R.total_cost hc
  · intro u
    have h := ENNReal.tsum_le_tsum (fun n ↦ hl n u)
    rwa [ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at h
  exact ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne')

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairBlock -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z} {a : Ω → A}
    {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

lemma dispersion_scale (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y)
    (g : Ω → Z) (hc : Measurable c) (r : ℝ≥0∞) :
    dispersion μ v g (fun z ↦ r * c z) = r * dispersion μ v g c := by
  let K := posterior μ v g
  unfold dispersion compare
  rw [← lintegral_const_mul r (measurable_atCost (P := K) (Q := K) hc)]
  exact lintegral_congr fun y ↦ lintegral_const_mul r
    (show Measurable (fun z ↦ c (y,z)) from hc.comp measurable_prodMk_left)

omit [StandardBorelSpace Z] [Nonempty Z] in
lemma Motion.cost_le (L : Motion Y A Z) (h : ∀ z, c z ≤ M) (n : ℕ) :
    ∀ z, L.cost c n z ≤ M := by
  induction n with
  | zero => exact h
  | succ n ih => exact L.step_le ih

omit [StandardBorelSpace Z] [Nonempty Z] in
lemma Motion.potential_le (L : Motion Y A Z) (h : ∀ z, c z ≤ M) (n : ℕ)
    (u : Y × (Z × Z)) : L.potential c n u ≤ n * M := by
  rw [Motion.potential_sum]
  have ht := Finset.sum_le_sum (s := Finset.range n) (fun i _ ↦ L.cost_le h i u)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using ht

variable {T : Ω → Ω} {L : Motion Y A Z}

/-- It suffices to contract one block in mean. No regularity of c is
needed beyond measurability and the displayed bounds. -/
theorem Realizes.block (R : Realizes L μ v a g T) (hc : Measurable c)
    (hl : ∀ z, c z ≤ M) (hM : M ≠ ∞) (n : ℕ) {r : ℝ≥0∞} (hr : r < 1)
    (h : ∀ z, L.cost c n z ≤ r * c z) :
    dispersion μ v g c ≤ (n * M * excess μ v a g) / (1 - r) := by
  have hfin := ne_top_of_le_ne_top hM (dispersion_le R.visible hl μ g)
  have hx := dispersion_mono (μ := μ) (v := v) (g := g)
    (c := L.cost c n) (d := fun z ↦ r * c z) h
  rw [dispersion_scale μ v g hc r] at hx
  have ht := (R.finite_time hc n (L.potential_le hl n)
    (ENNReal.mul_ne_top (by finiteness) hM)).1
  rw [ENNReal.le_div_iff_mul_le (Or.inl (tsub_pos_of_lt hr).ne')
    (Or.inl (ENNReal.sub_ne_top ENNReal.one_ne_top)), mul_comm,
    ENNReal.sub_mul (fun _ _ ↦ hfin), one_mul]
  exact tsub_le_iff_left.mpr (ht.trans (add_le_add hx le_rfl))

end PairCost

end FlagRecovery.Decoder
end
