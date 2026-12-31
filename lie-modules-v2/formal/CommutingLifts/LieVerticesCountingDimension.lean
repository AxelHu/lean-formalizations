module
public import CommutingLifts.LieVerticesCountingTail

/-!
# The tail on the individual copies and the local dimension
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open MulAction

variable {G X : Type} [Group G] [Fintype G] [MulAction G X] {p : ℕ}
    {ι : Type} [Fintype ι] {Q : ι → Subgroup G} {y : ℕ → ℕ}

/-- Dimension of the rank-at-least-b part, with one index per summand. -/
def tailDimension (p : ℕ) (Q : ι → Subgroup G) (b : ℕ) :=
  ∑ i : ι, if b ≤ height p (Q i) then (Q i).index * size p (height p (Q i)) else 0

theorem collected (hs : ∀ i, Supported (Q i) X p) (b : ℕ) :
    tailDimension p Q b =
      ∑ V ∈ upper p G X b, weight Q V * size p (height p V) := by
  let f (V : Subgroup G) := if b ≤ height p V then size p (height p V) else 0
  refine Eq.trans ?_ (Eq.trans (sum_copies Q hs f) ?_)
  · apply sum_congr rfl
    intro i _
    have hc : Fintype.card (G ⧸ Q i) = (Q i).index := by
      rw [← Nat.card_eq_fintype_card]
      rfl
    simp_rw [f, fun q : G ⧸ Q i => (coset_conjugate q).level p]
    rw [sum_const, card_univ, smul_eq_mul, hc]
    split <;> simp
  · rw [upper, sum_filter]
    apply sum_congr rfl
    intro V _
    simp only [f, mul_ite, mul_zero]

theorem Copies.tail [Fact p.Prime] (h : Copies p X Q y)
    (hs : ∀ i, Supported (Q i) X p) (b : ℕ) :
    tailDimension p Q b = (stratum p G X b).card * size p b * y b :=
  (collected hs b).trans (Counting.tail (h.triangular hs) b)

/-- The orbit factor in the rank-b local dimension, including the zero convention. -/
def orbitFactor (p n b : ℕ) :=
  if p^b ∣ n then (p^b) ^ (n / p^b - 1) * (n / p^b - 1).factorial else 0

def localSize (p n b : ℕ) := p ^ (b.choose 2) * orbitFactor p n b

theorem localSize_zero (p n : ℕ) : localSize p n 0 = (n-1).factorial := by
  simp [localSize, orbitFactor]

theorem localSize_not_dvd {p n b : ℕ} (h : ¬ p^b ∣ n) : localSize p n b = 0 := by
  simp [localSize,orbitFactor,h]

theorem total [Fact p.Prime] {n : ℕ} (h : Copies p X Q (localSize p n))
    (hs : ∀ i, Supported (Q i) X p) :
    tailDimension p Q 0 = (n-1).factorial := by
  have hs' : stratum p G X 0 = {⊥} := by
    ext V
    rw [mem_stratum,mem_singleton]
    refine ⟨fun hv => ?_, fun he => he.symm ▸ ⟨supported_bot p G X, height_bot p G⟩⟩
    exact (Subgroup.eq_of_le_of_card_ge bot_le (by
      rw [card_height hv.1,hv.2,pow_zero,Subgroup.card_bot])).symm
  rw [h.tail hs, hs', card_singleton, size_zero, localSize_zero, one_mul, one_mul]

theorem tail_not_dvd [Fact p.Prime] {n b : ℕ} (h : Copies p X Q (localSize p n))
    (hs : ∀ i, Supported (Q i) X p) (hn : ¬p^b ∣ n) :
    tailDimension p Q b = 0 := by
  rw [h.tail hs,localSize_not_dvd hn,mul_zero]

end
end CommutingLifts.LieVertices.Counting
