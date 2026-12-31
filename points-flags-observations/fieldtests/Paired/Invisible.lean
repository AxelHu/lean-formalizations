import Paired.Rigidity

/-! # Stationarity gives a common invariant space -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Invisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}

def invisible (μ : Measure X) (z n : X → E) : Submodule ℝ (Field E) where
  carrier := {F | ∀ᵐ x ∂μ, inner ℝ (n x) (readAt (z x) F) = 0}
  zero_mem' := ae_of_all _ fun _ ↦ by simp
  add_mem' hf hg := by
    simp only [Set.mem_setOf_eq] at hf hg ⊢
    filter_upwards [hf,hg] with x h₁ h₂
    rw [map_add,inner_add_right,h₁,h₂,add_zero]
  smul_mem' c _ hf := by
    simp only [Set.mem_setOf_eq] at hf ⊢
    filter_upwards [hf] with x hx
    rw [map_smul,real_inner_smul_right,hx,mul_zero]

lemma invisible_iff {F : Field E} :
    F ∈ invisible μ z n ↔ ∀ᵐ x ∂μ, incidence F (z x) (n x) = 0 := by
  simp only [incidence,abs_eq_zero]
  rfl

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma all_at_once {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [MeasurableSpace W] {p : Measure W} {U : Submodule ℝ V}
    (f : W → V →ₗ[ℝ] V) (h : ∀ v ∈ U, ∀ᵐ w ∂p, f w v ∈ U) :
    ∀ᵐ w ∂p, ∀ v ∈ U, f w v ∈ U := by
  let e := Module.finBasis ℝ U
  have hh := ae_all_iff.mpr (fun i ↦ h _ (e i).property)
  filter_upwards [hh] with w hw
  have hi : Submodule.span ℝ (Set.range e) ≤ U.comap ((f w).domRestrict U) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hw i
  rw [e.span_eq] at hi
  exact fun v hv ↦ hi (show (⟨v,hv⟩ : U) ∈ ⊤ from trivial)

lemma constants_proper [IsProbabilityMeasure μ] (hu : ∀ x, ‖n x‖ = 1) :
    constants (invisible μ z n) ≠ ⊤ := by
  intro ht
  let e := Module.finBasis ℝ E
  have hh (i) : ∀ᵐ x ∂μ, inner ℝ (n x) (e i) = 0 := by
    have hi : (e i,(0:Endo E)) ∈ invisible μ z n := Submodule.eq_top_iff'.mp ht (e i)
    simpa [incidence,atPoint] using invisible_iff.mp hi
  obtain ⟨x,hx⟩ := (ae_all_iff.mpr hh).exists
  let f : E →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ inner ℝ (n x) y
      map_add' := fun _ _ ↦ inner_add_right ..
      map_smul' := fun _ _ ↦ real_inner_smul_right .. }
  have ht' : Submodule.span ℝ (Set.range e) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hx i
  rw [e.span_eq] at ht'
  have hz : inner ℝ (n x) (n x) = 0 := ht' (show n x ∈ (⊤ : Submodule ℝ E) from trivial)
  have hn := hu x
  rw [inner_self_eq_zero.mp hz,norm_zero] at hn
  exact zero_ne_one hn

end Invisible

section Source

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}
    [FiniteDimensional ℝ E]
    {W : Type u} [MeasurableSpace W] {p : Measure W}

/-- Source law for one step or for a block. The sign of the unit normal is arbitrary. -/
structure Action (p : Measure W) (μ : Measure X) (z n : X → E) where
  step : W × X → X
  law : MeasurePreserving step (p.prod μ) μ
  A : W → Endo E
  B : W → Endo E
  trans : W → E
  left : ∀ w y, A w (B w y) = y
  point : ∀ w x, z (step (w,x)) = A w (z x)+trans w
  normal : ∀ w x, ∃ u : ℝ,
    ContinuousLinearMap.adjoint (B w) (n x) = u • n (step (w,x))

namespace Action
variable (m : Action p μ z n)

theorem invariant [IsProbabilityMeasure μ] (hu : ∀ x, ‖n x‖ = 1) :
    ∀ᵐ w ∂p, stable (invisible μ z n) (m.A w) (m.B w) (m.trans w) := by
  apply all_at_once (U := invisible μ z n) (fun w ↦ onFields (m.A w) (m.B w) (m.trans w))
  intro F hF
  have ho := m.law.quasiMeasurePreserving.ae (invisible_iff.mp hF)
  filter_upwards [Measure.ae_ae_of_ae_prod ho] with w hw
  apply invisible_iff.mpr
  filter_upwards [hw] with x hx
  have he := incidence_change F (m.A w) (m.B w) (z x) (m.trans w) (n x) (n (m.step (w,x)))
    (hu _) (hu _) (m.normal w x)
  rw [← m.point,hx,mul_zero] at he
  exact le_antisymm he (abs_nonneg _)

theorem span_of_test [IsProbabilityMeasure μ] (hu : ∀ x, ‖n x‖ = 1)
    (hr : irreducible p m.A) (hn : ∀ c, ¬∀ᵐ w ∂p, m.A w c+m.trans w = c)
    (ht : ∃ᶠ w in ae p, separated (m.A w) (m.B w)) :
    ∀ F, (∀ᵐ x ∂μ, incidence F (z x) (n x) = 0) → F = 0 := by
  obtain ⟨w,hs,hw⟩ := (ht.and_eventually (m.invariant hu)).exists
  exact fun F hF ↦ rigidity hr m.left hn (constants_proper hu)
    (m.invariant hu) ⟨_,_,_,m.left w,hs,hw⟩ F (invisible_iff.mpr hF)

end Action

end Source

end Paired
end
