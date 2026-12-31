module

public import CommutingLifts.LieVerticesSmithReduced

/-!
# A prime-to-p bound for the saturation quotient from the surviving Smith rank
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open Smith

variable {M ι : Type} [AddCommGroup M] {r p : ℕ} [Fact p.Prime]
    {F : End ℤ M} (s : Basis.SmithNormalForm F.range ι r)

/-- Preserving the generic rank modulo p gives one prime-to-p multiplier
working for every vector in the saturation of the integral image. -/
theorem prime_bound {K : Type} [Field K] [CharP K p] [Fintype ι] (h : r ≤ Fintype.card (live K s)) :
    ∃ k : ℤ, ¬(p : ℤ) ∣ k ∧ Bound k F.range := by
  have hle : Fintype.card (live K s) ≤ r := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun i : live K s => i.val) Subtype.val_injective
  have hp := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have hv := (full_count s K).mp (le_antisymm hle h)
  refine ⟨∏ i, s.a i,?_,bound_of_diagonal s fun i => dvd_prod_of_mem _ (mem_univ i)⟩
  intro hd
  obtain ⟨i,_,hi⟩ := (hp.dvd_finsetProd_iff _).mp hd
  exact hv i ((CharP.intCast_eq_zero_iff K p _).mpr hi)

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module (ZMod p) W]
    {f : M →ₗ[ℤ] V} {g : M →ₗ[ℤ] W} {S : End ℚ V} {T : End (ZMod p) W}

theorem bound_of_rank [Fintype ι] (b : Basis ι ℤ M)
    (hq : Extension ℚ f) (hp : Extension (ZMod p) g)
    (hs : ∀ x, S (f x) = f (F x)) (ht : ∀ x, T (g x) = g (F x))
    (h : finrank ℚ S.range ≤ finrank (ZMod p) T.range) :
    ∃ k : ℤ, ¬(p : ℤ) ∣ k ∧ Bound k F.range := by
  obtain ⟨a,w⟩ := F.range.smithNormalForm b
  rw [rank_char_zero w hq hs,rank_reduced hp w ht] at h
  exact prime_bound w (K := ZMod p) h

end
end CommutingLifts.LieVertices.TraceRank
