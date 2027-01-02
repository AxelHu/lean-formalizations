module
public import TriplePrice.FilteredMinors
public import TriplePrice.Pinning

/-!
# Relative prefixes on a split image

At the trivial valuation the identity between the image heights has
exact prefixes given by the sorted differences. All row/column maps
in Lower are allowed, including non-order-preserving enumerations.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Profile Matrix Finset Pin

def zeroValue (K : Type*) [Field K] : Value K where
  v _ := 0
  mul := by simp
  add := by
    intro a b h
    by_cases ha : a = 0
    · subst a
      exact Or.inr ⟨by simpa using h, le_rfl⟩
    exact Or.inl ⟨ha, le_rfl⟩

variable {n : ℕ} {K : Type*} [Field K]

def into (k : Fin n) := Fin.castLE (Nat.succ_le_of_lt k.isLt)

theorem into_sum (d : Fin n → ℝ) (k : Fin n) :
    (∑ j : Fin (k.val + 1), d (into k j)) = initialSum d k := by
  unfold initialSum
  have hi : Function.Injective (into k) := fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)
  refine Fintype.sum_of_injective (into k) hi _ _ ?_ ?_
  · intro j hj
    have h : ¬j ≤ k := by
      intro h
      exact hj ⟨⟨j.val, Nat.lt_succ_of_le h⟩, rfl⟩
    exact ite_eq_right h
  · intro j
    have h : into k j ≤ k := Nat.le_of_lt_succ j.isLt
    exact (ite_eq_left h).symm

theorem smallest (d : Fin n → ℝ) (h : Monotone d) (k : Fin n)
    (p : Fin (k.val+1) → Fin n) (hp : Function.Injective p) :
    initialSum d k ≤ ∑ j, d (p j) := by
  let g (i : Fin n) := min (d i - d k) 0
  have hi : Function.Injective (into k) := fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)
  have h₀ : (∑ j, g (into k j)) ≤ ∑ j, g (p j) := by
    rw [← sum_image hi.injOn, ← sum_image hp.injOn]
    calc
      _ = ∑ i, g i := by
        apply sum_subset (subset_univ _)
        intro j _ hj
        have h' : ¬j ≤ k := by
          intro h'
          exact hj (mem_image.mpr ⟨⟨j.val, Nat.lt_succ_of_le h'⟩, mem_univ _, rfl⟩)
        exact min_eq_right (sub_nonneg.mpr (h (le_of_not_ge h')))
      _ ≤ _ := sum_le_sum_of_subset_of_nonpos (subset_univ _) fun _ _ _ => min_le_right _ _
  have h₁ : ∑ j, (d (into k j) - d k) ≤ ∑ j, (d (p j) - d k) := by
    refine le_trans ?_ (h₀.trans (sum_le_sum fun _ _ => min_le_left _ _))
    exact sum_le_sum fun j _ => le_min le_rfl
      (sub_nonpos.mpr (h (show into k j ≤ k from Nat.le_of_lt_succ j.isLt)))
  rw [sum_sub_distrib, sum_sub_distrib, into_sum] at h₁
  linarith only [h₁]

theorem identity_prefix (a b : Fin n → ℝ) (hm : Monotone (fun j => b j - a j))
    (k : Fin n) (q : ℝ) :
    Lower (zeroValue K) (1 : Matrix (Fin n) (Fin n) K) b a (k.val+1) q ↔
      q ≤ initialSum (fun j => b j - a j) k := by
  constructor
  · intro h
    have hm' : (1 : Matrix (Fin n) (Fin n) K).submatrix (into k) (into k) = 1 := by
      ext i j
      have hi : Function.Injective (into k) := fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)
      simp only [submatrix_apply, Matrix.one_apply, hi.eq_iff]
    have hd := h (into k) (into k) (by rw [hm', det_one]; exact one_ne_zero)
    rw [← into_sum, sum_sub_distrib]
    simpa only [zeroValue, zero_add] using hd
  intro h r c hd
  have hi : Function.Injective c := by
    intro i j e
    by_contra hn
    exact hd (det_zero_of_column_eq hn (fun l => congrArg (fun v => (1 : Matrix (Fin n) (Fin n) K) (r l) v) e))
  rw [Matrix.det_apply'] at hd
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero hd
  have he (j) : r (σ j) = c j := by
    by_contra hn
    exact hσ (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (by simp [hn])))
  have hh := h.trans (smallest _ hm k c hi)
  rw [sum_sub_distrib] at hh
  rw [← Equiv.sum_comp σ (fun j => b (r j))]
  simpa only [zeroValue, zero_add, he] using hh

end TriplePrice.Flags
