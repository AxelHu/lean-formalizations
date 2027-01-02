import FWTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq τ] {δ : ℝ} (X : Matrix ι κ ℝ) (U : Matrix κ τ ℝ)

omit [DecidableEq τ] in
theorem recovery_psd (hδ : 0 < δ) : (recovery X δ U).PosSemidef := by
  have h := (gram_pos hδ X).inv.posSemidef.conjTranspose_mul_mul_same (X * U)
  rwa [conjTranspose_eq_transpose_of_trivial] at h

theorem recovery_cap (hδ : 0 < δ) (hU : Uᵀ * U = 1) :
    (1 - recovery X δ U).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_one.sub (recovery_psd X U hδ).isHermitian) ?_
  intro v
  have h := gap_nonneg hδ X (U *ᵥ v)
  rw [gap_pullback, hU] at h
  simpa only [star_trivial] using h

lemma eval_cap {A : Matrix τ τ ℝ} (hA : A.PosSemidef)
    (hcap : (1 - A).PosSemidef) (i : τ) :
    (PosSemidef.one.add hA).isHermitian.eigenvalues i ≤ 2 := by
  let h := (PosSemidef.one.add hA).isHermitian
  let v : τ → ℝ := h.eigenvectorBasis i
  have hv : v ≠ 0 := by
    intro he
    have hn := h.star_eigenvectorUnitary_mulVec i
    change _ *ᵥ v = _ at hn
    rw [he, mulVec_zero] at hn
    simpa using (congrFun hn i)
  have hd : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  have ha := hcap.dotProduct_mulVec_nonneg v
  have hb : v ⬝ᵥ ((1 + A) *ᵥ v) = h.eigenvalues i * (v ⬝ᵥ v) := by
    change v ⬝ᵥ ((1 + A) *ᵥ (h.eigenvectorBasis i).ofLp) = _
    rw [h.mulVec_eigenvectorBasis, dotProduct_smul]
    rfl
  rw [star_trivial, Matrix.sub_mulVec, one_mulVec, dotProduct_sub] at ha
  rw [add_mulVec, one_mulVec, dotProduct_add] at hb
  change h.eigenvalues i ≤ 2
  exact le_of_mul_le_mul_right (by linarith) hd

omit [Fintype τ] [DecidableEq τ] in
lemma prod_loss (f : τ → ℝ) (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1)
    (s : Finset τ) : 1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hp : ∏ k ∈ s, f k ≤ 1 :=
      prod_le_one (fun k _ => h₀ k) (fun k _ => h₁ k)
    nlinarith [mul_nonneg (sub_nonneg.mpr (h₁ i)) (sub_nonneg.mpr hp)]

omit [DecidableEq τ] in
lemma sum_loss (f : τ → ℝ) (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1) :
    ∑ i, (1 - f i) ≤ Fintype.card τ * (1 - ∏ i, f i) := by
  calc
    _ ≤ ∑ _i : τ, (1 - ∏ i, f i) := by
      refine sum_le_sum fun i _ => sub_le_sub_left ?_ _
      have h : ∏ a, f a ≤ ∏ a ∈ ({i} : Finset τ), f a :=
        prod_le_prod_of_subset_of_le_one (subset_univ _) (fun k _ => h₀ k)
          (fun k _ _ => h₁ k)
      simpa using h
    _ = _ := by simp [mul_sub]

end FiniteWhitney
