import MeshCounts.Marked

/-! # Integral lower triangular matrices and elementary shears -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Integer

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}

def Whole (X : Frame d) := ∀ i j, ∃ z : ℤ, (z:ℝ) = X.val i j

structure Integral (X : Frame d) : Prop where
  lower : CutRecovery.Lower X
  whole : Whole X
  opposite : Whole X⁻¹

lemma lower_inv (h : CutRecovery.Lower X) : CutRecovery.Lower X⁻¹ :=
  ⟨h.right,h.left,h.counit,h.unit⟩

lemma Whole.mul (hx : Whole X) (hy : Whole Y) : Whole (X*Y) := by
  choose a ha using hx
  choose b hb using hy
  intro i j
  refine ⟨∑ k, a i k * b k j,?_⟩
  simp only [Int.cast_sum,Int.cast_mul,ha,hb,Units.val_mul,Matrix.mul_apply]

lemma whole_one : Whole (1 : Frame d) := by
  intro i j
  refine ⟨if i = j then 1 else 0,?_⟩
  by_cases he : i = j <;> simp [he]

lemma integral_one : Integral (1 : Frame d) :=
  ⟨lower_one,whole_one,by rw [inv_one];exact whole_one⟩

lemma Integral.mul (hx : Integral X) (hy : Integral Y) : Integral (X*Y) :=
  ⟨lower_mul hx.lower hy.lower,hx.whole.mul hy.whole,
    by rw [mul_inv_rev]; exact hy.opposite.mul hx.opposite⟩

lemma Integral.inv (hx : Integral X) : Integral X⁻¹ :=
  ⟨lower_inv hx.lower,hx.opposite,by rw [inv_inv];exact hx.whole⟩

/-- Fractional part in the matrix group. Only the strict lower entries
are constrained here. -/
def Box (Z : Frame d) := ∀ i j, j < i → Z.val i j ∈ Ico (0:ℝ) 1

def Fits (X M : Frame d) := Integral M ∧ Box (M⁻¹ * X)

end Integer

section Shear

open Matrix
variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}

def shear (h : j < i) (z : ℤ) : Frame d where
  val := transvection i j (z:ℝ)
  inv := transvection i j (-(z:ℝ))
  val_inv := by rw [transvection_mul_transvection_same i j h.ne',add_neg_cancel,transvection_zero]
  inv_val := by rw [transvection_mul_transvection_same i j h.ne',neg_add_cancel,transvection_zero]

lemma below (h : j < i) (r : ℝ) :
    (∀ a b, a < b → transvection i j r a b = 0) ∧
    ∀ a, transvection i j r a a = 1 := by
  constructor
  · intro a b hab
    rw [transvection,Matrix.add_apply,Matrix.one_apply_ne hab.ne,
      Matrix.single_apply_of_ne,zero_add]
    rintro ⟨rfl,rfl⟩
    exact h.not_ge hab.le
  · intro a
    rw [transvection,Matrix.add_apply,Matrix.one_apply_eq,Matrix.single_apply_of_ne,add_zero]
    rintro ⟨rfl,rfl⟩
    exact lt_irrefl _ h

lemma integral_shear (h : j < i) (z : ℤ) : Integral (shear h z) := by
  have h₁ := below h (z:ℝ)
  have h₂ := below h (-(z:ℝ))
  refine ⟨⟨h₁.1,h₂.1,h₁.2,h₂.2⟩,?_,?_⟩
  · intro a b
    refine ⟨transvection i j z a b,?_⟩
    simp only [shear,transvection,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,
      Int.cast_add,Int.cast_ite,Int.cast_one,Int.cast_zero]
  · intro a b
    refine ⟨transvection i j (-z) a b,?_⟩
    change _ = transvection i j (-(z:ℝ)) a b
    simp only [transvection,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,
      Int.cast_add,Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_neg]

lemma shear_row (h : j < i) (z : ℤ) (Z : Frame d) (a b : Fin d) :
    ((shear h z)⁻¹ * Z).val a b =
      if a = i then Z.val a b - (z:ℝ)*Z.val j b else Z.val a b := by
  change (transvection i j (-(z:ℝ)) * Z.val) a b = _
  by_cases ha : a = i
  · subst a
    rw [transvection_mul_apply_same,if_pos rfl,neg_mul,sub_eq_add_neg]
  · rw [transvection_mul_apply_of_ne _ _ _ _ ha,if_neg ha]

end Shear

end FlagTiles
end
