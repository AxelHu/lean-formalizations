module
public import CommutingLifts.LieVerticesDeflationBase

/-!
# Restriction to an arbitrary p-subgroup of a section of the symmetric group.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Smith IndFixed Dynkin Counting Flags.Partition
namespace Deflation

variable {n p : ℕ} [Fact p.Prime] {H : Subgroup (Sn n)} {T : Type} [Group T]
    (φ : H →* T) (hφ : Function.Surjective φ)

variable {J : Type} [Group J] [Fintype J] (i : J →* T) (hi : Function.Injective i)

include hi in
theorem section_sub (hn : 1 ≤ n) (hj : IsPGroup p J) :
    SupportedCopies (R := Zp p) (J := J)
      (A := ↥(invariants (Norms.sub (lieRep (Zp p) n) H) φ))
      p ((quotientLie (Zp p) φ hφ).comp i) := by
  obtain ⟨I,fi,Q,h,m,⟨D⟩⟩ := section_p (onto φ i hi) (surj φ hφ i hi) hn hj
  refine ⟨I,fi,Q,h,m,⟨?_⟩⟩
  unfold LieLattice.copies InducedCopies at D ⊢
  exact pullFactors φ hφ i (lieRep (Zp p) n) hi D

include hi in
theorem section_list (hn : 1 ≤ n) (hj : IsPGroup p J) :
    ByRestriction (A := ↥(invariants (Norms.sub (lieRep (Zp p) n) H) φ))
      (R := Zp p) (G := J) (PrimeLine.B p) ((quotientLie (Zp p) φ hφ).comp i) :=
  by_restriction (section_sub φ hφ i hi hn hj)

theorem quotient_sub (K : Subgroup H) [K.Normal] (V : Subgroup (H ⧸ K))
    (hn : 1 ≤ n) (hv : IsPGroup p V) :
    SupportedCopies (R := Zp p) (J := V)
      (A := ↥(invariants (Norms.sub (lieRep (Zp p) n) H) (QuotientGroup.mk' K)))
      p ((quotientLie (Zp p) (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)).comp
        V.subtype) :=
  section_sub (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
    V.subtype V.subtype_injective hn hv

end Deflation

end LieVertices

end
end CommutingLifts
