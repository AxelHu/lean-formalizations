import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! ### BandShear -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! One flag coordinate in a fixed graph chart. -/

open Matrix
open scoped Matrix

namespace Shear
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def move (M : Matrix ι ι ℝ) (i : ι) (b : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  M.updateRow i (M i + t • b)

def extend (M : Matrix ι ι ℝ) (y b : ι → ℝ) (d : ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  fromBlocks M (of fun j _ => y j) (of fun _ j => b j) (of fun _ _ => d)

def phase (M : Matrix ι ι ℝ) (i : ι) (y b a : ι → ℝ) (d t : ℝ) : ℝ :=
  a ⬝ᵥ ((move M i b t)⁻¹ *ᵥ (y + Pi.single i (t*d)))

lemma det_move (M : Matrix ι ι ℝ) (i : ι) (b : ι → ℝ) (t : ℝ) :
    (move M i b t).det = M.det + t * (M.updateRow i b).det := by
  rw [move, det_updateRow_add, updateRow_eq_self, det_updateRow_smul]

lemma det_extend {M : Matrix ι ι ℝ} (h : M.det ≠ 0) (y b : ι → ℝ) (d : ℝ) :
    (extend M y b d).det = M.det * (d - b ⬝ᵥ (M⁻¹ *ᵥ y)) := by
  letI := M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr h)
  rw [extend, det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_unique (n := Unit), Matrix.mul_assoc]
  simp only [Matrix.sub_apply, Matrix.mul_apply, of_apply, mulVec, dotProduct]

lemma cofactor {M : Matrix ι ι ℝ} (h : M.det ≠ 0) (a : ι → ℝ) (i : ι) :
    M.det * (a ᵥ* M⁻¹) i = (M.updateRow i a).det := by
  have hu := congrFun (M.det_smul_inv_vecMul_eq_cramer_transpose a
    (isUnit_iff_ne_zero.mpr h)) i
  rw [Pi.smul_apply, smul_eq_mul, cramer_apply, updateCol_transpose, det_transpose] at hu
  exact hu

lemma residual {M : Matrix ι ι ℝ} (h : M.det ≠ 0) (i : ι) (y b : ι → ℝ) (d t : ℝ) :
    (y + Pi.single i (t*d)) - move M i b t *ᵥ (M⁻¹ *ᵥ y) =
      Pi.single i (t * (d - b ⬝ᵥ (M⁻¹ *ᵥ y))) := by
  have eq : M *ᵥ (M⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h), one_mulVec]
  ext j
  have row : M j ⬝ᵥ (M⁻¹ *ᵥ y) = y j := congrFun eq j
  rw [Pi.sub_apply, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  change (y j + _) - (move M i b t) j ⬝ᵥ (M⁻¹ *ᵥ y) = _
  by_cases hj : j = i
  · subst j
    rw [move, updateRow_self, add_dotProduct, smul_dotProduct, smul_eq_mul, row, if_pos rfl,
      if_pos rfl]
    ring
  · rw [move, updateRow_ne hj, row, if_neg hj, if_neg hj]
    ring

private lemma cancel_divisors (u t x y m n : ℝ) (hm : m ≠ 0) (hn : n ≠ 0) :
    u * (t * (x-y)) = t * (n*u) * (m * (x-y)) / (m*n) := by
  field_simp

omit [Fintype ι] in
lemma replace_again (M : Matrix ι ι ℝ) (i : ι) (b a : ι → ℝ) (t : ℝ) :
    (move M i b t).updateRow i a = M.updateRow i a := by
  ext j l
  by_cases hj : j = i
  · subst j
    rw [updateRow_self, updateRow_self]
  · unfold move
    simp only [updateRow_ne hj]

lemma solve {N : Matrix ι ι ℝ} (hN : N.det ≠ 0) (x y a : ι → ℝ) (i : ι)
    (v : ℝ) (hv : y - N *ᵥ x = Pi.single i v) :
    a ⬝ᵥ (N⁻¹ *ᵥ y) - a ⬝ᵥ x = (a ᵥ* N⁻¹) i * v := by
  have eq : (a ᵥ* N⁻¹) ⬝ᵥ (N *ᵥ x) = a ⬝ᵥ x := by
    rw [← dotProduct_mulVec a N⁻¹, mulVec_mulVec, nonsing_inv_mul N (isUnit_iff_ne_zero.mpr hN),
      one_mulVec]
  calc
    _ = (a ᵥ* N⁻¹) ⬝ᵥ y - (a ᵥ* N⁻¹) ⬝ᵥ (N *ᵥ x) :=
      congrArg₂ (· - ·) (dotProduct_mulVec a N⁻¹ y) eq.symm
    _ = _ := by rw [← dotProduct_sub, hv, dotProduct_single]

private lemma formula {u v t x y m n a : ℝ}
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : n*u = a) (hv : v = m*(x-y)) :
    u * (t * (x-y)) = t * a * v / (m*n) := by
  rw [← ha, hv]
  exact cancel_divisors _ _ _ _ _ _ hm hn

theorem difference {M : Matrix ι ι ℝ} (h : M.det ≠ 0)
    (i : ι) (y b a : ι → ℝ) (d t : ℝ) (ht : (move M i b t).det ≠ 0) :
    phase M i y b a d t - a ⬝ᵥ (M⁻¹ *ᵥ y) =
      t * (M.updateRow i a).det * (extend M y b d).det /
        (M.det * (move M i b t).det) := by
  have hc := (cofactor ht a i).trans (congrArg Matrix.det (replace_again M i b a t))
  have hr := residual h i y b d t
  have hs := solve ht (M⁻¹ *ᵥ y) (y + Pi.single i (t*d)) a i
    (t * (d - b ⬝ᵥ (M⁻¹ *ᵥ y))) hr
  have hf := @formula ((a ᵥ* (move M i b t)⁻¹) i) (extend M y b d).det t d
    (b ⬝ᵥ (M⁻¹ *ᵥ y)) M.det (move M i b t).det (M.updateRow i a).det
    h ht hc (det_extend h y b d)
  unfold phase
  exact hs.trans hf

end Shear

end BandEnergy
end

/-! ### BandDerivative -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! A two-point formula on the chart and its differential. -/
open Matrix Filter Topology
open scoped Matrix

namespace Shear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem two_points {M : Matrix ι ι ℝ} (h : M.det ≠ 0) (i : ι) (y b a : ι → ℝ)
    (d s t : ℝ) (hs : (move M i b s).det ≠ 0) (ht : (move M i b t).det ≠ 0) :
    phase M i y b a d t - phase M i y b a d s =
      (t - s) * (M.updateRow i a).det * (extend M y b d).det /
        ((move M i b s).det * (move M i b t).det) := by
  rw [← sub_sub_sub_cancel_right (phase M i y b a d t)
    (phase M i y b a d s) (a ⬝ᵥ (M⁻¹ *ᵥ y)),
    difference h i y b a d t ht, difference h i y b a d s hs]
  field_simp
  simp only [det_move]
  ring

private lemma quotient_at {a b c s : ℝ} (h : a + s*b ≠ 0) :
    HasDerivAt (fun t => (t-s) * c / (a + t*b)) (c / (a+s*b)) s := by
  have num : HasDerivAt (fun t : ℝ => (t-s) * c) c s := by
    simpa using (((hasDerivAt_id' s).sub_const s).mul_const c)
  have den : HasDerivAt (fun t : ℝ => a + t*b) b s := by
    simpa only [one_mul] using (((hasDerivAt_id' s).mul_const b).const_add a)
  convert num.div den h using 1
  field_simp
  ring

theorem differential {M : Matrix ι ι ℝ} (h : M.det ≠ 0) (i : ι) (y b a : ι → ℝ)
    (d s : ℝ) (hs : (move M i b s).det ≠ 0) :
    HasDerivAt (phase M i y b a d)
      ((M.updateRow i a).det * (extend M y b d).det / (move M i b s).det^2) s := by
  let c := (M.updateRow i a).det * (extend M y b d).det / (move M i b s).det
  have den : M.det + s * (M.updateRow i b).det ≠ 0 := by rw [← det_move]; exact hs
  have hc : ContinuousAt (fun t : ℝ => M.det + t * (M.updateRow i b).det) s :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hg := (quotient_at (c := c) den).add_const (phase M i y b a d s)
  have aux : c / (M.det + s * (M.updateRow i b).det) =
      (M.updateRow i a).det * (extend M y b d).det / (move M i b s).det^2 := by
    rw [← det_move]
    unfold c
    rw [div_div, pow_two]
  rw [← aux]
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually_ne den] with t ht
  have ht' : (move M i b t).det ≠ 0 := by rw [det_move]; exact ht
  apply sub_eq_iff_eq_add.mp
  rw [two_points h i y b a d s t hs ht', ← det_move]
  unfold c
  ring

end Shear

end BandEnergy
end
