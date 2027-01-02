import TSLast
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
open Finset
namespace ThinSums

variable {𝕜 ι E V : Type*} [Field 𝕜]
variable [AddCommGroup E] [Module 𝕜 E] [AddCommGroup V] [Module 𝕜 V]

variable {A : ι → E →ₗ[𝕜] V} {σ : E →ₗ[𝕜] 𝕜} {u : E}
variable [Fintype ι] [DecidableEq ι] {r : ι → ℕ} {L : ι → V →ₗ[𝕜] 𝕜}

lemma det_one_of_order (M : Matrix ι ι 𝕜) (hi : Function.Injective r)
    (h : ∀ i j, r i ≤ r j → M i j = if j = i then 1 else 0) : M.det = 1 := by
  rw [Matrix.det_apply', sum_eq_single (1 : Equiv.Perm ι)]
  · simp [show ∀ i, M i i = 1 from fun i => by rw [h i i le_rfl, if_pos rfl]]
  · intro e _ he
    have hex : ∃ i, r (e i) < r i := by
      by_contra! hn
      have hm : ∃ i, e i ≠ i := by
        by_contra! hall
        apply he
        exact Equiv.ext hall
      obtain ⟨i, hne⟩ := hm
      have lt : r i < r (e i) :=
        lt_of_le_of_ne (hn i) (fun hri => hne (hi hri.symm))
      have hs : ∑ j, r j < ∑ j, r (e j) :=
        sum_lt_sum (fun j _ => hn j) ⟨i, mem_univ i, lt⟩
      rw [Equiv.sum_comp e r] at hs
      exact (lt_irrefl _ hs)
    obtain ⟨i, hlt⟩ := hex
    have hne : i ≠ e i := fun heq => (ne_of_lt hlt) (congrArg r heq.symm)
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ i)
    rw [h (e i) i hlt.le, if_neg hne]
  · simp

/-- The oriented determinant after applying the recovery rows is always
    one, even if the order is not the native enumeration of the indices. -/
theorem RecoveryOn.det_one (h : RecoveryOn A σ u univ r L)
    (p : ι → E) (hp : ∀ i, σ (p i) = 1) :
    Matrix.det (Matrix.of (fun i j => L i (A j (p j)))) = 1 := by
  have hi : Function.Injective r := fun i j => h.2.1 i (mem_univ i) j (mem_univ j)
  apply det_one_of_order _ hi
  intro i j hij
  rw [Matrix.of_apply, h.2.2.2 i (mem_univ i) j (mem_univ j) hij, hp]

end ThinSums
