import Jets.Sampling

/-! # Probing through inverse homogeneous maps -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Jets
open LocalTest.Masked.Atlas

section Lift

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An affine chart in homogeneous coordinates. Polynomial relations
inside the image do not have to be listed. -/
structure Lift (I V : Type*) [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  up : (I → ℝ) → V
  den : V →L[ℝ] ℝ
  read : V →L[ℝ] (I → ℝ)
  diff : Differentiable ℝ up
  one : ∀ z, den (up z) = 1
  out : ∀ z, read (up z) = z

namespace Lift

variable (F : Lift I V)

def linearTests : (V →L[ℝ] ℝ) →ₗ[ℝ] ((I → ℝ) → ℝ) where
  toFun g x := g (F.up x)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def coordinates := LinearMap.range F.linearTests

/-- The sole density hypothesis. Functions are tested on the
embedded chart, not on an unconstrained ambient tensor space. -/
def Total (μ : Measure (I → ℝ)) : Prop := ∀ m : ℕ, Determines μ (F.coordinates^m)

lemma test {μ : Measure (I → ℝ)} [FiniteDimensional ℝ V] (h : F.Total μ) :
    Testing μ F.coordinates := by
  refine ⟨?_,?_,h⟩
  · unfold coordinates
    exact Module.Finite.iff_fg.mp inferInstance
  rintro _ ⟨g,rfl⟩
  exact g.continuous.comp F.diff.continuous

def denominator (A : V ≃L[ℝ] V) (z : I → ℝ) := F.den (A (F.up z))

def displacement (A : V ≃L[ℝ] V) (y z : I → ℝ) :=
  F.read (A (F.up z)) - F.denominator A z • y

lemma den_mem (A : V ≃L[ℝ] V) : F.denominator A ∈ F.coordinates :=
  ⟨F.den.comp A.toContinuousLinearMap,rfl⟩

lemma diff_mem (A : V ≃L[ℝ] V) (y : I → ℝ) (l : I) :
    (fun x ↦ F.displacement A y x l) ∈ F.coordinates := by
  let T : V →L[ℝ] ℝ := (ContinuousLinearMap.proj l).comp
    (F.read.comp A.toContinuousLinearMap)
  let L : V →L[ℝ] ℝ := (y l) • (F.den.comp A.toContinuousLinearMap)
  refine ⟨T-L,?_⟩
  funext x
  change F.read (A (F.up x)) l - y l * F.denominator A x =
    F.read (A (F.up x)) l - F.denominator A x * y l
  rw [mul_comm]

/-- Inverse images off the chart hyperplane stay in the lifted
variety up to scaling. -/
def Preserves (A : V ≃L[ℝ] V) : Prop :=
  ∀ z, let a := A.symm (F.up z)
       F.den a ≠ 0 → a = F.den a • F.up ((F.den a)⁻¹ • F.read a)

end Lift

end Lift

section Inverse

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Lift

variable {F : Lift I V} {A : V ≃L[ℝ] V} {z y : I → ℝ}
    {B : ℕ → V ≃L[ℝ] V} {t : ℕ → ℝ} {a : V}

def extract (F : Lift I V) (x : V) := (F.den x)⁻¹ • F.read x

theorem Preserves.pull (hA : F.Preserves A) (ha : a = A.symm (F.up z))
    (hh : F.den a ≠ 0) :
    F.denominator A (F.extract a) = (F.den a)⁻¹ ∧
    ∀ y, F.displacement A y (F.extract a) = F.denominator A (F.extract a) • (z-y) := by
  have he : a = F.den a • F.up (F.extract a) := by
    subst a
    exact hA z hh
  have hh' : A (F.up (F.extract a)) = (F.den a)⁻¹ • F.up z := by
    have hm := congrArg A he
    rw [map_smul] at hm
    have hr : A a = F.up z := by rw [ha,ContinuousLinearEquiv.apply_symm_apply]
    rw [hr] at hm
    rw [hm,inv_smul_smul₀ hh]
  have hd : F.denominator A (F.extract a) = (F.den a)⁻¹ := by
    rw [denominator,hh',map_smul,F.one,smul_eq_mul,mul_one]
  refine ⟨hd,fun y ↦ ?_⟩
  rw [displacement,hh',map_smul,F.out,hd,smul_sub]

theorem lift_error (F : Lift I V) (y v : I → ℝ)
    (ht : ∀ i, 0 < t i) (ht' : Tendsto t atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ i : ℕ in atTop,
      ‖F.up (y+t i • v) - F.up y‖ ≤ C * t i := by
  obtain ⟨C,hC⟩ := (F.diff y).isBigO_sub.bound
  have hz := tendsto_const_nhds (x := y) |>.add (ht'.smul (tendsto_const_nhds (x := v)))
  rw [zero_smul,add_zero] at hz
  refine ⟨C*‖v‖,?_⟩
  filter_upwards [hz.eventually hC] with i hi
  simp only [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (ht i).le] at hi
  exact hi.trans_eq (by ring)

theorem inverse_limit (ht : ∀ i, 0 < t i) (ht' : Tendsto t atTop (𝓝 0))
    (hi : Tendsto (fun i ↦ ‖(B i).symm.toContinuousLinearMap‖ * t i) atTop (𝓝 0))
    (ha : Tendsto (fun i ↦ (B i).symm (F.up y)) atTop (𝓝 a)) (v : I → ℝ) :
    Tendsto (fun i ↦ (B i).symm (F.up (y+t i • v))) atTop (𝓝 a) := by
  obtain ⟨C,hC⟩ := F.lift_error y v ht ht'
  have hl := hi.const_mul C
  rw [mul_zero] at hl
  have hd : Tendsto (fun i ↦ (B i).symm (F.up (y+t i • v) - F.up y)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun i ↦ norm_nonneg _) ?_ hl
    filter_upwards [hC] with i hx
    apply ((B i).symm.toContinuousLinearMap.le_opNorm _).trans
    exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (by ring)
  simpa only [map_sub,sub_add_cancel,zero_add] using hd.add ha

end Lift

end Inverse

section Reach

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Lift

variable {F : Lift I V} {A : V ≃L[ℝ] V} {z y : I → ℝ}
    {B : ℕ → V ≃L[ℝ] V} {t : ℕ → ℝ} {a : V}

/-- Convergence of inverse anchors in the chart supplies all
directions, with no simultaneous conditioning on the tail. -/
theorem reach (hA : ∀ i, F.Preserves (B i))
    (ht : ∀ i, 0 < t i) (ht' : Tendsto t atTop (𝓝 0))
    (hi : Tendsto (fun i ↦ ‖(B i).symm.toContinuousLinearMap‖ * t i) atTop (𝓝 0))
    (ha : Tendsto (fun i ↦ (B i).symm (F.up y)) atTop (𝓝 a)) (h : F.den a = 1)
    (v : I → ℝ) :
    Reaches (fun i ↦ F.denominator (B i)) (fun i ↦ F.displacement (B i) y) t v := by
  let b := fun i ↦ (B i).symm (F.up (y+t i • v))
  have hb : Tendsto b atTop (𝓝 a) := inverse_limit ht ht' hi ha v
  have hd := (F.den.continuous.tendsto a).comp hb
  rw [h] at hd
  have hr := (hd.inv₀ one_ne_zero).smul ((F.read.continuous.tendsto a).comp hb)
  let x := fun i ↦ F.extract (b i)
  have hx : Tendsto x atTop (𝓝 ((1:ℝ)⁻¹ • F.read a)) := hr
  refine ⟨_,hx.isCompact_insert_range,1/2,by norm_num,?_⟩
  filter_upwards [hd.eventually (lt_mem_nhds zero_lt_one),
    hd.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with i hl hu
  change 0 < F.den (b i) at hl
  change F.den (b i) < 2 at hu
  obtain ⟨h₁,h₂⟩ := (hA i).pull (z := y+t i • v) (a := b i) rfl hl.ne'
  refine ⟨x i,Set.mem_insert_of_mem _ (Set.mem_range_self i),?_,?_⟩
  · dsimp only [x]
    rw [h₁,abs_of_pos (inv_pos.mpr hl),← one_div]
    exact one_div_le_one_div_of_le hl hu.le
  simpa only [add_sub_cancel_left] using h₂ y

end Lift

end Reach

end LocalTest.Masked.Jets
end
