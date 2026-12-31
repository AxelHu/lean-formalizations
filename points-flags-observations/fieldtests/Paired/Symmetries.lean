import Paired.Invisible
import Paired.Central
import Mathlib.LinearAlgebra.Determinant

/-! # Linear parts admitting an affine symmetry -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Scaling

open Critical.Shuffle
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Module.Basis ι ℝ E)

def scaled (x : SLg ι) (a : ℝ) : Endo E :=
  Real.exp a • (Matrix.toLin e e x.val).toContinuousLinearMap

lemma scaled_apply (x : SLg ι) (a : ℝ) (y : E) :
    scaled e x a y = Real.exp a • (Matrix.toLin e e x.val) y := rfl

lemma scaled_one (a : ℝ) (y : E) : scaled e 1 a y = Real.exp a • y := by
  rw [scaled_apply,Matrix.SpecialLinearGroup.coe_one,Matrix.toLin_one,LinearMap.id_apply]

lemma scaled_id : scaled e 1 0 = 1 := by
  ext y
  rw [scaled_one,Real.exp_zero,one_smul]
  rfl

lemma scaled_mul (x y : SLg ι) (a b : ℝ) :
    scaled e (x*y) (a+b) = scaled e x a * scaled e y b := by
  ext v
  rw [ContinuousLinearMap.mul_apply,scaled_apply,scaled_apply,scaled_apply,
    Matrix.SpecialLinearGroup.coe_mul,Matrix.toLin_mul_apply e e e,
    Real.exp_add,mul_smul,map_smul,smul_comm (Real.exp a)]

lemma scaled_left (x : SLg ι) (a : ℝ) (v : E) :
    scaled e x a (scaled e x⁻¹ (-a) v) = v := by
  rw [← ContinuousLinearMap.mul_apply,← scaled_mul,mul_inv_cancel,add_neg_cancel,scaled_id]
  rfl

/-- Classical Zariski density, restricted to the positive linear words
in every full set of letters. The scalar coordinate is left unnormalized. -/
def full (e : Module.Basis ι ℝ E) {W : Type*} [MeasurableSpace W]
    (p : Measure W) (A : W → Endo E) :=
  ∀ s : Set W, (∀ᵐ w ∂p, w ∈ s) →
    DenseIn entries {x : SLg ι | ∃ a, scaled e x a ∈ Submonoid.closure (A '' s)} ∧
    ∃ (x : SLg ι) (a : ℝ), a ≠ 0 ∧ scaled e x a ∈ Submonoid.closure (A '' s)

end Scaling

section Admissible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Submodule ℝ (Field E)}

/-- The linear parts admitting some translate that preserves the family. -/
def admissible (K : Submodule ℝ (Field E)) (A : Endo E) :=
  ∃ (B : Endo E) (b : E), (∀ x, A (B x) = x) ∧ stable K A B b

namespace admissible
variable {A B : Endo E}

lemma one (K : Submodule ℝ (Field E)) : admissible K 1 := by
  refine ⟨1,0,fun _ ↦ rfl,?_⟩
  intro F hF
  have he : pullField 1 1 0 F = F := by
    apply fields_ext
    intro x
    rw [atPoint_pull,add_zero]
    rfl
  rwa [he]

lemma mul (h : admissible K A) (k : admissible K B) : admissible K (A*B) := by
  obtain ⟨C,b,hc,hu⟩ := h
  obtain ⟨D,d,hd,hv⟩ := k
  refine ⟨D*C,A d+b,?_,?_⟩
  · intro x
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hd,hc]
  intro F hF
  have he : pullField (A*B) (D*C) (A d+b) F =
      pullField B D d (pullField A C b F) := by
    apply fields_ext
    intro x
    simp only [atPoint_pull,ContinuousLinearMap.mul_apply,map_add,add_assoc]
  rw [he]
  exact hv _ (hu _ hF)

lemma acts [FiniteDimensional ℝ E] (h : admissible K A) (hin : ∀ x, A (B x) = x) :
    ∃ b : E, stable K A B b := by
  obtain ⟨C,b,hc,h⟩ := h
  have he : C = B := by
    ext x
    exact ((inverse_right hin) (C x)).symm.trans (congrArg B (hc x))
  exact ⟨b,he ▸ h⟩

lemma inv [FiniteDimensional ℝ E] (h : admissible K A) (hin : ∀ x, A (B x) = x) :
    admissible K B := by
  obtain ⟨b,hb⟩ := h.acts hin
  refine ⟨A,-(B b),inverse_right hin,?_⟩
  have he (F : Field E) : pullField B A (-(B b)) (pullField A B b F) = F := by
    apply fields_ext
    intro x
    rw [atPoint_pull,atPoint_pull,hin,map_add,map_neg,hin,hin,add_assoc,
      neg_add_cancel,add_zero]
  let T := (onFields A B b).restrict (p := K) (q := K) hb
  have hi : Function.Injective T := by
    intro F G hFG
    apply Subtype.ext
    rw [← he F,← he G]
    exact congrArg (pullField B A (-(B b))) (congrArg Subtype.val hFG)
  intro F hF
  obtain ⟨G,hG⟩ := LinearMap.injective_iff_surjective.mp hi ⟨F,hF⟩
  have hh : pullField A B b G.val = F := congrArg Subtype.val hG
  rw [← hh,he]
  exact G.property

lemma words {s : Set (Endo E)} (h : ∀ A ∈ s, admissible K A)
    {B : Endo E} (hB : B ∈ Submonoid.closure s) : admissible K B :=
  Submonoid.closure_induction (motive := fun A _ ↦ admissible K A) h
    (one K) (fun _ _ _ _ u v ↦ u.mul v) hB

end admissible

end Admissible

section Slice

open Critical.Shuffle
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Module.Basis ι ℝ E) (K : Submodule ℝ (Field E))

def slice (a : ℝ) := {x : SLg ι | admissible K (scaled e x a)}

lemma slice_mul {a b : ℝ} {x y : SLg ι}
    (hx : x ∈ Zcl entries (slice e K a)) (hy : y ∈ Zcl entries (slice e K b)) :
    x*y ∈ Zcl entries (slice e K (a+b)) := by
  refine extend (fun g ↦ g*y) (sl_translates.right y) ?_ x hx
  intro g hg
  refine extend (fun h ↦ g*h) (sl_translates.left g) ?_ y hy
  intro h hh
  apply subset_Zcl
  change admissible K (scaled e (g*h) (a+b))
  rw [scaled_mul]
  exact admissible.mul hg hh

lemma slice_inv {a : ℝ} {x : SLg ι}
    (hx : x ∈ Zcl entries (slice e K a)) :
    x⁻¹ ∈ Zcl entries (slice e K (-a)) := by
  refine extend (fun g ↦ g⁻¹) (fun j ↦ regular_inverse j.1 j.2) ?_ x hx
  intro g hg
  exact subset_Zcl _ _ (admissible.inv hg (scaled_left e g a))

def central : Critical.Shuffle.Lift ι where
  has x a := x ∈ Zcl entries (slice e K a)
  one := by
    apply subset_Zcl
    change admissible K (scaled e 1 0)
    rw [scaled_id]
    exact admissible.one _
  mul hx hy := slice_mul e K hx hy
  inv hx := slice_inv e K hx
  closed x hx p hp h := hx p hp (fun g hg ↦ hg p hp h)

/-- With even one nonzero scalar, the identity lies in the closure
of a nonzero slice. The scalar need not vary independently of the matrix. -/
lemma central_point {s : Set (SLg ι)} (dense : DenseIn entries s)
    (h : ∀ x ∈ s, ∃ a, admissible K (scaled e x a))
    {x : SLg ι} {a : ℝ} (hx : admissible K (scaled e x a)) :
    (1 : SLg ι) ∈ Zcl entries (slice e K a) := by
  have h₀ := (central e K).derived dense (by
    intro g hg
    obtain ⟨b,hb⟩ := h g hg
    exact ⟨b,subset_Zcl _ _ hb⟩) x⁻¹
  have he := slice_mul e K (a := 0) (b := a) (x := x⁻¹) (y := x) h₀
    (subset_Zcl _ _ hx)
  rwa [inv_mul_cancel,zero_add] at he

end Slice

end Paired
end
