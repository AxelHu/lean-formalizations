module
public import CommutingLifts.LieVerticesOrbitRankPrime

/-!
# Parity rank with no assumption on the characteristic.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module LinearMap
namespace OrbitRank

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]

open Differential

variable [FiniteDimensional K V]

theorem rank_on (S : Submodule K V) (f : End K V) :
    finrank K (S.map f) + finrank K (S ⊓ ker f : Submodule K V) = finrank K S := by
  have h := (f.comp S.subtype).finrank_range_add_finrank_ker
  rw [range_comp, Submodule.range_subtype, ker_comp,
    ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype] at h
  exact h

theorem hom_dim (d : End K V) (sq : d * d = 0) :
    finrank K (Homology d) + 2 * finrank K (range d) = finrank K V := by
  have h := (boundaries d).finrank_quotient_add_finrank
  have he : finrank K (boundaries d) = finrank K (range d) :=
    (Submodule.comapSubtypeEquivOfLe (show range d ≤ ker d from
      range_le_ker_iff.mpr sq)).finrank_eq
  rw [he] at h
  change finrank K (Homology d) + _ = _ at h
  have := d.finrank_range_add_finrank_ker
  omega

theorem rank_parity (d e : End K V) (sq : d * d = 0)
    (proj : ∀ v, e (e v) = e v) (flip : ∀ v, e (d v) + d (e v) = d v)
    (acyclic : ∀ v, d v = 0 → e v = v → v ∈ range d) :
    finrank K (range d) = finrank K (range e) := by
  have a : (range d).map e = range e ⊓ ker d := by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      refine ⟨⟨_,rfl⟩,?_⟩
      change d (e (d x)) = 0
      have hz (z : V) : d (d z) = 0 := LinearMap.congr_fun sq z
      rw [eq_sub_of_add_eq (flip x), map_sub, hz, hz, sub_zero]
    · rintro _ ⟨⟨x,rfl⟩,hx⟩
      exact ⟨e x,acyclic _ hx (proj x),proj x⟩
  have b : (range e).map d = range d ⊓ ker e := by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      refine ⟨⟨_,rfl⟩,?_⟩
      exact add_right_cancel ((flip (e x)).trans (by rw [proj, zero_add]))
    · rintro _ ⟨⟨x,rfl⟩,hx⟩
      exact ⟨e x,⟨_,rfl⟩, by simpa only [show e (d x) = 0 from hx, zero_add] using flip x⟩
  rw [← rank_on (range d) e, ← rank_on (range e) d, a, b, add_comm]

end OrbitRank

end LieVertices

end
end CommutingLifts
