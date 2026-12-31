module

public import CommutingLifts.LieVerticesMapLiftLift
public import Mathlib.Algebra.BigOperators.Associated

/-!
# Full image modulo p gives full integral rank and a prime-to-p multiplier
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

open Submodule

variable {B V ι : Type} [AddCommGroup B] [AddCommGroup V]
    {p r : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype ι]
    {g : B →ₗ[ℤ] V} {L : Submodule ℤ B}
    (s : Basis.SmithNormalForm L ι r)
    (hg : Extension (ZMod p) g)
    (ht : Function.Surjective (g.comp L.subtype))

include ht in
omit [Fintype ι] in
theorem image_span :
    ⊤ ≤ span (ZMod p) (Set.range fun i => g (s.bN i).val) := by
  intro z _
  obtain ⟨x,rfl⟩ := ht z
  let N := span (ZMod p) (Set.range fun i => g (s.bN i).val)
  rw [← s.bN.sum_repr x,map_sum]
  apply N.sum_mem
  intro i _
  rw [map_zsmul,← Int.cast_smul_eq_zsmul (ZMod p)]
  exact N.smul_mem _ (subset_span ⟨i,rfl⟩)

include s hg ht in
theorem image_size : Fintype.card ι = r := by
  have h := finrank_le_of_span_eq_top (top_unique (image_span (p := p) s ht))
  rw [← hg.size,finrank_eq_card_basis s.bM,Fintype.card_fin] at h
  exact le_antisymm h (by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective s.f s.f.injective)

include s hg ht in
theorem image_diagonal : ∀ i, ¬(p : ℤ) ∣ s.a i := by
  have hi : LinearIndependent (ZMod p) (fun i => g (s.bN i).val) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (image_span (p := p) s ht) (by
      rw [← hg.size,finrank_eq_card_basis s.bM,Fintype.card_fin,image_size s hg ht])
  intro i hd
  apply hi.ne_zero i
  rw [s.snf,map_zsmul,← Int.cast_smul_eq_zsmul (ZMod p),
    (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hd,zero_smul]

include s hg ht in
theorem image_full :
    ∃ k : ℤ, ¬(p : ℤ) ∣ k ∧ ∀ y : B, k • y ∈ L := by
  let k := ∏ i, s.a i
  have hk : ¬(p : ℤ) ∣ k := by
    intro h
    obtain ⟨i,_,hi⟩ :=
      ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_finsetProd_iff _).mp h
    exact image_diagonal s hg ht i hi
  have hh : Bound k L := bound_of_diagonal s (fun i => dvd_prod_of_mem _ (mem_univ i))
  have hs : Function.Surjective s.f :=
    (Fintype.bijective_iff_injective_and_card s.f).mpr
      ⟨s.f.injective,(Fintype.card_fin _).trans (image_size s hg ht).symm⟩ |>.2
  refine ⟨k,hk,?_⟩
  intro y
  rw [← s.bM.sum_repr y,smul_sum]
  apply L.sum_mem
  intro j _
  obtain ⟨i,rfl⟩ := hs j
  rw [smul_comm]
  apply L.smul_mem
  exact hh _ _ (Smith.nonzero s i) ((s.snf i) ▸ (s.bN i).property)

end
end CommutingLifts.LieVertices.MapLift
