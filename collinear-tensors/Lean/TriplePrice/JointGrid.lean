module
public import TriplePrice.Coupling

/-!
# An exact finite joint realization of the expected dimensions

A grid of size m times the sample size suffices when m is divisible by
every positive integer up to every vertex dimension. On an open grid
interval the maximizing dimension cannot jump. We prove the discrete
derivative identity directly by divisibility, with no integration.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Coupling

open Module Finset
open scoped Classical
variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Fintype I]

def optimum (X : I → Submodule k V) (m j : ℕ) : ℤ :=
  score X m j (selected X m j)

/-- A right endpoint maximizer of greatest dimension is also optimal at
the preceding grid point, provided the stated divisibilities hold. -/
theorem grid_prev (X : I → Submodule k V) (m j : ℕ)
    (hm : ∀ b, 0 < b → b ≤ finrank k V → b ∣ m) :
    optimum X m j = score X m j (selected X m (j+1)) := by
  let A := selected X m (j+1)
  let B := selected X m j
  have h1 : score X m (j+1) B ≤ score X m (j+1) A :=
    (selected_best X m (j+1)).optimal B
  have h2 : score X m j A ≤ score X m j B := (selected_best X m j).optimal A
  change score X m j B = score X m j A
  have jump (C : Submodule k V) :
      score X m j C = score X m (j+1) C + dim C := by
    unfold score
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega
  by_cases h : dim B ≤ dim A
  · have := jump A
    have := jump B
    omega
  have h3 : score X m (j+1) B < score X m (j+1) A := by
    apply lt_of_le_of_ne h1
    intro he
    exact h ((selected_best X m (j+1)).maximal B he)
  have hd : (dim B : ℤ) - dim A ∣ (m : ℤ) := by
    have hB := dim_le B
    have hdiv := hm (dim B - dim A) (by omega) (by omega)
    rw [← Nat.cast_sub (show dim A ≤ dim B from by omega)]
    exact Int.ofNat_dvd.mpr hdiv
  have hgap : (dim B : ℤ) - dim A ≤ score X m (j+1) A - score X m (j+1) B := by
    apply Int.le_of_dvd (by omega)
    unfold score
    rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub, ← neg_sub (dim B : ℤ) (dim A : ℤ)]
    exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right (dvd_neg.mpr dvd_rfl) _)
  have h4 := jump A
  have h5 := jump B
  omega

theorem grid_difference (X : I → Submodule k V) (m j : ℕ)
    (hm : ∀ b, 0 < b → b ≤ finrank k V → b ∣ m) :
    optimum X m j - optimum X m (j+1) = dim (selected X m (j+1)) := by
  rw [grid_prev X m j hm]
  unfold optimum score
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  omega

theorem optimum_zero (X : I → Submodule k V) (m : ℕ) :
    optimum X m 0 = (m : ℤ) * ∑ i, (dim (X i) : ℤ) := by
  have h : overlap X (selected X m 0) ≤ ∑ i, dim (X i) :=
    Finset.sum_le_sum fun _ _ => dim_mono inf_le_right
  have ht : overlap X ⊤ = ∑ i, dim (X i) := by
    unfold overlap
    exact sum_congr rfl fun i _ => by rw [inf_eq_right.mpr le_top]
  apply le_antisymm
  · unfold optimum score
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact Int.mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Int.natCast_nonneg _)
  · have ho := (selected_best X m 0).optimal ⊤
    change score X m 0 ⊤ ≤ optimum X m 0 at ho
    simpa only [score, ht, Nat.cast_sum, Nat.cast_zero, zero_mul, sub_zero] using ho

theorem optimum_end (X : I → Submodule k V) (m : ℕ) :
    optimum X m (m * Fintype.card I) = 0 := by
  let j := m * Fintype.card I
  have hn (A : Submodule k V) : score X m j A ≤ 0 := by
    unfold score j
    rw [sub_nonpos, Nat.cast_mul, mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left (by exact_mod_cast overlap_le X A) (Int.natCast_nonneg _)
  have h0 : dim (⊥ : Submodule k V) = 0 := finrank_bot k V
  have hb : overlap X ⊥ = 0 := by
    exact Nat.eq_zero_of_le_zero (by simpa [h0] using overlap_le X ⊥)
  have h := (selected_best X m j).optimal ⊥
  change score X m j ⊥ ≤ optimum X m j at h
  change optimum X m j = 0
  apply le_antisymm
  · exact hn _
  · simpa only [score, hb, h0, Nat.cast_zero, mul_zero, sub_zero] using h

/-- Uniform sampling on the new common grid preserves expected dimension
exactly. Use the same N for all vertices of a diagram. -/
theorem exact_marginal (X : I → Submodule k V) (N : ℕ) (hd : finrank k V ≤ N) :
    ∑ j ∈ Finset.range (N.factorial * Fintype.card I),
      (dim (selected X N.factorial (j+1)) : ℤ) =
      (N.factorial : ℤ) * ∑ i, (dim (X i) : ℤ) := by
  have hm : ∀ b, 0 < b → b ≤ finrank k V → b ∣ N.factorial :=
    fun _ hb he => Nat.dvd_factorial hb (he.trans hd)
  simp_rw [← grid_difference X N.factorial _ hm]
  rw [Finset.sum_range_sub', optimum_zero, optimum_end, sub_zero]

end TriplePrice.Coupling
