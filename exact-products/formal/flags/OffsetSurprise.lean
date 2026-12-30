import ChooseAxis

/-!
Boundary charges for one of the two arrays. Freeze all other
randomizations. For each depth count the offsets at which the
depth is actually reached as a boundary step. The extra history can
depend on the offset and on all the previous answers.
-/

noncomputable section
namespace FlagRecovery.Clock
open PadicOverlap PadicOverlap.Law DiagonalDimension DiagonalOverlap Finset
open scoped Classical

variable {Ω K X Y O : Type*} [Fintype Ω] (μ : Law Ω) (key : Ω → K)
  (f : ℕ → Ω → X) (prior : ℕ → O → Ω → Y)
open Block

theorem history (i : ℕ) (o : O)
    (reads : ∀ u v, prior i o u = prior i o v →
      finer key (records f i) u = finer key (records f i) v) :
    CE μ (prior i o) (f i) ≤ CE μ (finer key (records f i)) (f i) :=
  CE_coarse _ _ _ _ reads

/-- For a current depth i and offset o the block position is i-o
in the cyclic group. Unreached depths incur no cost. -/
theorem offset_total [AddCommGroup O] (edge : ℕ → Finset O) (bad : Finset O)
    (index : ℕ → O)
    (hits : ∀ i, ∀ o ∈ edge i, index i-o ∈ bad)
    (reads : ∀ i, ∀ o ∈ edge i, ∀ u v, prior i o u = prior i o v →
      finer key (records f i) u = finer key (records f i) v)
    (N : ℕ) :
    (∑ i ∈ range N, ∑ o ∈ edge i, CE μ (prior i o) (f i)) ≤
      bad.card * CE μ key (records f N) := by
  rw [list_chain,mul_sum]
  refine sum_le_sum ?_
  intro i _
  have small : (edge i).card ≤ bad.card := by
    apply card_le_card_of_injOn (fun o => index i-o) (hits i)
    intro x _ y _ eq
    exact sub_right_injective eq
  have bound := sum_le_sum (s := edge i) fun o ho =>
    history μ key f prior i o (reads i o ho)
  rw [sum_const,nsmul_eq_mul] at bound
  refine bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) ?_)
  unfold CE
  exact sub_nonneg.mpr (H_pair_ge _ _ _)

end FlagRecovery.Clock
