module
public import FractionalOrbit.PackingBest

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- An actual direct sum of equal finite-dimensional subspaces, detectable
by the dimension of their linear sum. -/
def DirectRank (U : ι → Submodule K V) (r : ℕ) (S : Finset ι) : Prop :=
    finrank K (S.sup U : Submodule K V) = r * S.card

/-- Extension to an inclusionwise maximal direct-sum subfamily.
Every member of the original allowed set has nontrivial intersection with
the final span. -/
theorem maximal_direct_rank (U : ι → Submodule K V) (r : ℕ)
    (hr : 0 < r) (hrU : ∀ i, finrank K (U i) = r)
    (S J0 : Finset ι) (h0 : J0 ⊆ S) (hJ0 : DirectRank U r J0) :
    ∃ J : Finset ι, J0 ⊆ J ∧ J ⊆ S ∧ DirectRank U r J ∧
      ∀ i ∈ S, 1 ≤ finrank K (U i ⊓ J.sup U : Submodule K V) := by
  classical
  let P : ℕ → Prop := fun n => ∃ J : Finset ι, J0 ⊆ J ∧ J ⊆ S ∧
    DirectRank U r J ∧ J.card = n
  let k := Nat.findGreatest P S.card
  have hk : P k := Nat.findGreatest_spec (Finset.card_le_card h0)
    ⟨J0, Finset.Subset.refl _, h0, hJ0, rfl⟩
  obtain ⟨J,h0J,hJS,hJ,hJk⟩ := hk
  refine ⟨J,h0J,hJS,hJ,?_⟩
  intro i hi
  by_cases hmem : i ∈ J
  · rw [inf_eq_left.mpr (Finset.le_sup hmem), hrU]
    omega
  · by_contra! hn
    have hz : finrank K (U i ⊓ J.sup U : Submodule K V) = 0 := by omega
    let J' := insert i J
    have hJJ' : J ⊆ J' := Finset.subset_insert _ _
    have hJ'S : J' ⊆ S := Finset.insert_subset_iff.mpr ⟨hi,hJS⟩
    have hcard : J'.card = J.card + 1 := by simp [J',hmem]
    have hJ' : DirectRank U r J' := by
      unfold DirectRank
      rw [show J'.sup U = U i ⊔ J.sup U by simp [J',Finset.sup_insert], hcard, Nat.mul_add, Nat.mul_one]
      have hh := Submodule.finrank_sup_add_finrank_inf_eq (U i) (J.sup U)
      rw [hz, add_zero, hrU] at hh
      unfold DirectRank at hJ
      rw [hJ] at hh
      omega
    have hle : J'.card ≤ k := Nat.le_findGreatest (Finset.card_le_card hJ'S)
      (show P J'.card from ⟨J',h0J.trans hJJ',hJ'S,hJ',rfl⟩)
    omega

end DotExplore.Packing

end
