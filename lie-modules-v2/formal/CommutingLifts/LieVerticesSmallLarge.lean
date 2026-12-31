module

public import CommutingLifts.LieVerticesSmallLabels

/-!
# Large Lie ideals always have a proper splitting

In dividing characteristic, the existence of a nonzero projective
summand and failure of projectivity of the whole ideal suffice.
This joins the explicit prime-to-degree calculations and also
provides the obstruction used in the row of order two.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual Module

theorem projective_of_indecomposable {A : Type} [Ring A] {I : Submodule A A}
    (hi : Indecomposable A I) (hp : HasProjective I) : Projective A I := by
  obtain ⟨J,ht,hj,h,r,hr⟩ := hp
  let s : Retract A I J := ⟨Submodule.inclusion h,r,fun x => LinearMap.congr_fun hr x⟩
  have he := (primitive_one_iff.mpr hi).minimal s.proj ⟨one_mul _,mul_one _⟩ s.idem
    (s.ne_zero.mpr ht)
  exact Projective.of_split s.r s.i he

variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ}

include p in
theorem large_split (hn : 5 ≤ n) : Decomposable (GroupRing K n) (lie K n) := by
  by_cases hd : p ∣ n
  · have h := (has_projective_of_dvd_iff K p (by omega) hd).mpr hn
    by_contra he
    have hp := projective_of_indecomposable ⟨nontrivial_lie K (by omega),he⟩ h
    exact (projective_iff K p (by omega)).mp hp hd
  · exact split_of_not_dvd K p (by omega) hd

include p in
theorem large_has_projective (hn : 5 ≤ n) : HasProjective (lie K n) :=
  (has_projective_iff K p (by omega)).mpr (.inr hn)

end
end CommutingLifts.LieVertices.Small
