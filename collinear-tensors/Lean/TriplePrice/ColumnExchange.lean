module
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Max

/-!
# Simultaneous column exchange for weighted determinants

Cramer's rule gives the symmetric exchange inequality numerically, including
ties, arbitrary characteristic and dense real values. No genericity is used.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile

open Matrix Finset Function

/-- Additive non-Archimedean values. The value assigned to zero is unused. -/
structure Value (K : Type*) [Field K] where
  v : K → ℝ
  mul : ∀ {a b}, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b
  add : ∀ {a b}, a + b ≠ 0 →
    (a ≠ 0 ∧ v a ≤ v (a+b)) ∨ (b ≠ 0 ∧ v b ≤ v (a+b))

variable {K ι C : Type*} [Field K]

theorem Value.term (w : Value K) (t : ι → K) (s : Finset ι) (h : ∑ i ∈ s, t i ≠ 0) :
    ∃ i ∈ s, t i ≠ 0 ∧ w.v (t i) ≤ w.v (∑ j ∈ s, t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert i s hi ih =>
    rw [sum_insert hi] at h ⊢
    rcases w.add h with ⟨hn, he⟩ | ⟨hn, he⟩
    · exact ⟨i, mem_insert_self .., hn, he⟩
    obtain ⟨j, hj, hn', he'⟩ := ih hn
    exact ⟨j, mem_insert_of_mem hj, hn', he'.trans he⟩

variable [Fintype ι] [DecidableEq ι]

/-- Exchange a specified column of A against the columns of B. -/
theorem exchange_sum (A B : Matrix ι ι K) (i : ι) :
    B.det * A.det = ∑ j, (B.updateCol j (A.col i)).det * (A.updateCol i (B.col j)).det := by
  have he : (∑ j, B.cramer (A.col i) j • B.col j) = B.det • A.col i := by
    rw [← mulVec_cramer]
    ext k
    simp [mulVec, dotProduct, mul_comm]
  have ha := congrArg (fun x => A.cramer x i) he
  rw [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, cramer_apply] at ha
  have hu : A.updateCol i (A.col i) = A := updateCol_eq_self A i
  simp only [hu, det_updateCol_smul, smul_eq_mul, cramer_apply] at ha
  exact ha.symm

def frame (A : Matrix ι C K) (f : ι → C) := A.submatrix id f

omit [Field K] [Fintype ι] in
theorem frame_update (A : Matrix ι C K) (f : ι → C) (i : ι) (a : C) :
    frame A (update f i a) = (frame A f).updateCol i (A.col a) := by
  ext k j
  by_cases h : j = i <;> simp [frame, h]

theorem frame_injective {A : Matrix ι C K} {f : ι → C}
    (h : (frame A f).det ≠ 0) : Injective f := by
  intro i j hij
  by_contra hne
  exact h (det_zero_of_column_eq hne (fun k => by simp [frame, hij]))

theorem update_total {G : Type*} [AddCommMonoid G] (f : ι → C) (i : ι) (a : C)
    (b : C → G) :
    (∑ k, b (update f i a k)) + b (f i) = (∑ k, b (f k)) + b a := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun k => b (f k)) (mem_univ i),
    update_self]
  have h : ∑ k ∈ univ.erase i, b (update f i a k) = ∑ k ∈ univ.erase i, b (f k) := by
    exact sum_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]
  rw [h]
  ac_rfl

def score (w : Value K) (A : Matrix ι C K) (b : C → ℝ) (f : ι → C) :=
  w.v (frame A f).det + ∑ i, b (f i)

/-- The unweighted determinant identity also preserves the sum of the
two column charges, so the same exchange works at all column weights. -/
theorem value_exchange (w : Value K) (A : Matrix ι C K) (f g : ι → C)
    (hf : (frame A f).det ≠ 0) (hg : (frame A g).det ≠ 0) (i : ι) :
    ∃ j, (frame A (update f i (g j))).det ≠ 0 ∧
      (frame A (update g j (f i))).det ≠ 0 ∧
      ∀ b : C → ℝ, score w A b (update f i (g j)) + score w A b (update g j (f i))
        ≤ score w A b f + score w A b g := by
  have he : (frame A g).det * (frame A f).det = ∑ j,
      (frame A (update g j (f i))).det * (frame A (update f i (g j))).det := by
    simp only [frame_update]
    exact exchange_sum (frame A f) (frame A g) i
  have hn := mul_ne_zero hg hf
  rw [he] at hn
  obtain ⟨j, _, hj, hle⟩ := w.term _ _ hn
  have h₁ := right_ne_zero_of_mul hj
  have h₂ := left_ne_zero_of_mul hj
  rw [← he, w.mul h₂ h₁, w.mul hg hf] at hle
  refine ⟨j, h₁, h₂, fun b => ?_⟩
  unfold score
  linarith only [hle, update_total f i (g j) b, update_total g j (f i) b]

end TriplePrice.Profile
