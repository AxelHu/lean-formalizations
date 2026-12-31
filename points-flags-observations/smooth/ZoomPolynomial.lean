import FlagMinor

noncomputable section
namespace FlagRecovery.Smooth
open Matrix Finset

open MvPolynomial

/-! A substitute for reading off a multivariate coefficient.  Evaluate the
actual polynomial on two fixed lower matrices in the bounded input set. -/

variable {ι κ ν : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

abbrev TestRing (ν ι : Type) [LT ι] := MvPolynomial (ν ⊕ Lower ι) ℝ

def tailChart (ν : Type) (s : ι → ℝ) : Matrix ι ι (TestRing ν ι) :=
  Matrix.of fun a b =>
    if h : b < a then C (s a / s b) * X (Sum.inr ⟨(a,b), h⟩)
    else if a = b then 1 else 0

def zoom (P : Matrix κ ι (MvPolynomial ν ℝ)) (s : ι → ℝ) (J : κ → ι) :
    TestRing ν ι :=
  (cols (P.map (rename Sum.inl) * tailChart ν s) J).det

omit [Fintype ι] in
theorem tail_degree (s : ι → ℝ) (a b : ι) :
    (tailChart ν s a b).totalDegree ≤ 1 := by
  unfold tailChart
  rw [Matrix.of_apply]
  split
  · exact (totalDegree_mul _ _).trans (by simp)
  · split <;> simp

omit [Fintype ι] in
theorem eval_tail (s : ι → ℝ) (z : ν → ℝ) (x : Lower ι → ℝ) :
    (tailChart ν s).map (eval (Sum.elim z x)) = chart s x := by
  ext a b
  rw [Matrix.map_apply]
  by_cases h : b < a
  · simp [tailChart, chart, h]
  · by_cases e : a = b <;> simp [tailChart, chart, h, e]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem eval_data (P : Matrix κ ι (MvPolynomial ν ℝ)) (z : ν → ℝ) (x : Lower ι → ℝ) :
    (P.map (rename Sum.inl)).map (eval (Sum.elim z x)) = P.map (eval z) := by
  ext a b
  change eval (Sum.elim z x) (rename Sum.inl (P a b)) = eval z (P a b)
  rw [eval_rename]
  rfl

theorem eval_zoom (P : Matrix κ ι (MvPolynomial ν ℝ)) (s : ι → ℝ) (J : κ → ι)
    (z : ν → ℝ) (x : Lower ι → ℝ) :
    eval (Sum.elim z x) (zoom P s J) = read (P.map (eval z)) s J x := by
  rw [zoom, RingHom.map_det]
  unfold read
  have h : (P.map (rename Sum.inl) * tailChart ν s).map
        (eval (Sum.elim z x)) = P.map (eval z) * chart s x := by
    rw [Matrix.map_mul, eval_tail, eval_data]
  rw [← h]
  rfl

theorem zoom_degree (P : Matrix κ ι (MvPolynomial ν ℝ)) (s : ι → ℝ) (J : κ → ι)
    (m : ℕ) (hm : ∀ i j, (P i j).totalDegree ≤ m) :
    (zoom P s J).totalDegree ≤ Fintype.card κ * (m + 1) := by
  unfold zoom
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  refine (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_finset_prod _ _).trans ?_
  have h (k : κ) :
      (cols (P.map (rename Sum.inl) * tailChart ν s) J (σ k) k).totalDegree ≤ m + 1 := by
    rw [cols, Matrix.submatrix_apply, Matrix.mul_apply]
    apply totalDegree_finsetSum_le
    intro a _
    rw [Matrix.map_apply]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_rename_le _ _).trans (hm _ _)) (tail_degree _ _ _))
  exact (sum_le_sum (s := Finset.univ) fun k _ ↦ h k).trans (by simp)

end FlagRecovery.Smooth
