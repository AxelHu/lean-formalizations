import SharpTicks

/-!
## One joint orthonormalization, including singular covariance

A finite-dimensional subspace of the actual scalar L² classes is used,
so linearly dependent coordinates cause no invertibility problem.
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace Finset
open scoped ENNReal
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {θ : Ω ≃ᵐ Ω} {H : Past Ω} {F : Submodule ℝ (Lp ℝ 2 μ)}

/-- An invertible shift and its increasing family of past events. -/
structure PastAction (μ : Measure Ω) (θ : Ω ≃ᵐ Ω) (H : Past Ω) : Prop where
  ergodic : Ergodic θ μ
  le : H.sets ≤ m
  increasing : H.sets ≤ H.sets.comap θ

/-- Pointwise evaluations in a finite L² space are realized almost
everywhere for each direction. No assertion is made at every sample. -/
def Evaluates (d : Ω → F) : Prop :=
  ∀ z : F, ∀ᵐ x ∂μ, ⟪d x,z⟫_ℝ = z.val x

omit [IsProbabilityMeasure μ] in
theorem eval_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F)
    (f : ι → Ω → ℝ) (eq : ∀ i, f i =ᵐ[μ] (fun x => (b i).val x)) :
    Evaluates (fun x => ∑ i, f i x • b i) := by
  intro z
  have sum : ∑ i, ⟪b i,z⟫_ℝ • (b i).val = z.val := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul,b.repr_apply_apply] using
      congrArg Subtype.val (b.sum_repr z)
  have step := lp_sum univ (fun i => ⟪b i,z⟫_ℝ • (b i).val)
  rw [sum] at step
  have all := ae_all_iff.mpr (fun i => Lp.coeFn_smul ⟪b i,z⟫_ℝ (b i).val)
  filter_upwards [step,ae_all_iff.mpr eq,all] with x hx e he
  rw [hx]
  refine (sum_inner (𝕜 := ℝ) univ (fun i => f i x • b i) z).trans ?_
  exact sum_congr rfl fun i _ => by
    refine (real_inner_smul_left (b i) z (f i x)).trans ?_
    rw [e i,he i,Pi.smul_apply,smul_eq_mul,mul_comm]

omit [IsProbabilityMeasure μ] in
theorem Evaluates.gram {d : Ω → F} (h : Evaluates d) (u v : F) :
    (∫ x, ⟪d x,u⟫_ℝ * ⟪d x,v⟫_ℝ ∂μ) = ⟪u,v⟫_ℝ := by
  have e : ⟪u,v⟫_ℝ = ⟪u.val,v.val⟫_ℝ := rfl
  rw [e,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h u,h v] with x a b
  rw [a,b]
  exact mul_comm _ _

theorem forward_sum {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [bE : BorelSpace E]
    (action : PastAction μ θ H) (b : ι → E) (f : ι → Ω → ℝ)
    (adapted : ∀ i, Measurable[H.sets.comap θ] (f i))
    (square : ∀ i, MemLp (f i) 2 μ)
    (zero : ∀ i s, MeasurableSet[H.sets] s → (∫ x in s, f i x ∂μ) = 0)
    (gram : ∀ u v : E, (∫ x,
      ⟪∑ i, f i x • b i,u⟫_ℝ * ⟪∑ i, f i x • b i,v⟫_ℝ ∂μ) = ⟪u,v⟫_ℝ) :
    Forward μ (fun x => ∑ i, f i x • b i) θ H := by
  have fin (i) : MemLp (fun x => f i x • b i) 2 μ :=
    (memLp_const (p := ∞) (μ := μ) (b i)).smul (square i)
  have good := memLp_finset_sum univ (f := fun i x => f i x • b i) (fun i _ => fin i)
  refine ⟨action.ergodic,action.le,action.increasing,?_,
    (memLp_two_iff_integrable_sq_norm good.1).mp good,?_,gram⟩
  · exact Finset.measurable_fun_sum _ fun i _ => (adapted i).smul measurable_const
  · intro s hs
    rw [integral_finset_sum univ (f := fun i x => f i x • b i)
      (fun i _ => ((fin i).integrable (by norm_num)).integrableOn)]
    exact sum_eq_zero fun i _ => by rw [integral_smul_const,zero i s hs,zero_smul]

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [bF : BorelSpace F]

include bF in
theorem realize (action : PastAction μ θ H) (diff : ∀ z : F, Tick H θ z.val) :
    ∃ d : Ω → F, Forward μ d θ H ∧ Evaluates d := by
  let b := stdOrthonormalBasis ℝ F
  choose f adapted eq zero using fun i => diff (b i)
  have eval := eval_basis b f eq
  have sq (i) : MemLp (f i) 2 μ := (Lp.memLp (b i).val).ae_eq (eq i).symm
  exact ⟨_,forward_sum (E := F) (bE := bF) action b f adapted sq zero eval.gram,eval⟩

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure μ] in
theorem Evaluates.increments {d : Ω → F} (h : Evaluates d) (law : MeasurePreserving θ μ μ)
    (z : F) : ∀ᵐ x ∂μ, ∀ i : ℕ,
      ⟪sums d θ x (i+1) - sums d θ x i,z⟫_ℝ = z.val (θ^[i] x) := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [(law.iterate i).quasiMeasurePreserving.ae (h z)] with x hx
  simp only [sums,partials,sum_range_succ,add_sub_cancel_left]
  exact hx

end FlagRecovery.Barrier.Passage.Sharp
end
