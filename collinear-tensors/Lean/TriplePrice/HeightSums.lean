module
public import TriplePrice.ChartTransfer

/-!
# Shifts and repeated occurrences

Uniform height control passes to arbitrary shifted direct sums without
a factor for the number of summands. Two occurrences can refer to the
same space even on opposite sides of an arrow.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Chart
open Matrix Finset
open scoped Matrix

variable {K D H : Type*} [Field K] {r : D → Type*} [∀ a, Fintype (r a)]
  [∀ a, DecidableEq (r a)] [Fintype H] [DecidableEq H]

def assemble (X : (i : D) → Chart K (r i)) (u : H → D) (t : H → ℝ) :
    Chart K ((j : H) × r (u j)) where
  C := blockDiagonal' (fun j => (X (u j)).C)
  a := fun x => (X (u x.1)).a x.2 - t x.1
  nz := by
    have he : blockDiagonal' (fun j => (X (u j)).C) *
        blockDiagonal' (fun j => (X (u j)).C⁻¹) = 1 := by
      rw [← blockDiagonal'_mul]
      have he : (fun j => (X (u j)).C * (X (u j)).C⁻¹) =
          (1 : ∀ j, Matrix (r (u j)) (r (u j)) K) := by
        funext j
        exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (X (u j)).nz)
      rw [he, blockDiagonal'_one]
    have hd := congrArg Matrix.det he
    rw [det_mul, det_one] at hd
    exact left_ne_zero_of_mul (hd ▸ one_ne_zero)

theorem apply_assemble (X : (i : D) → Chart K (r i)) (u : H → D) (t : H → ℝ)
    (x : ((j : H) × r (u j)) → K) (j : H) (i : r (u j)) :
    ((assemble X u t).C *ᵥ x) ⟨j,i⟩ =
      ((X (u j)).C *ᵥ (fun z => x ⟨j,z⟩)) i := by
  simp only [assemble, mulVec, dotProduct, ← univ_sigma_univ, sum_sigma]
  rw [Fintype.sum_eq_single j]
  · simp
  · intro k hk
    exact sum_eq_zero fun l _ => by rw [blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]

theorem cut_assemble (X : (i : D) → Chart K (r i)) (w : Value K)
    (u : H → D) (t : H → ℝ) (x : ((j : H) × r (u j)) → K) (c : ℝ) :
    (assemble X u t).cut w x c ↔
      ∀ j, (X (u j)).cut w (fun z => x ⟨j,z⟩) (c + t j) := by
  constructor
  · intro h j i hi
    have he := h ⟨j,i⟩
    rw [apply_assemble] at he
    have hl := he hi
    simp only [assemble] at hl
    linarith
  · rintro h ⟨j,i⟩
    rw [apply_assemble]
    intro hi
    simp only [assemble]
    linarith [h j i hi]

theorem includes_assemble {X Y : (i : D) → Chart K (r i)} {w : Value K} {ε : ℝ}
    (h : ∀ i, (X i).includes (Y i) w ε) (u : H → D) (t : H → ℝ) :
    (assemble X u t).includes (assemble Y u t) w ε := by
  intro x c hc
  rw [cut_assemble] at hc ⊢
  intro j
  rw [sub_add_eq_add_sub]
  exact h (u j) _ _ (hc j)

end TriplePrice.Profile.Chart
