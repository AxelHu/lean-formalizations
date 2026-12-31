module
public import CommutingLifts.LieVerticesDeflationCut

/-!
# Every p-group quotient of any subgroup has an actual affine presentation.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Smith IndFixed Dynkin Counting Flags.Partition
namespace Deflation

variable {n p : ℕ} [Fact p.Prime] {H : Subgroup (Sn n)} {T : Type} [Group T] [Fintype T]
    (φ : H →* T) (hφ : Function.Surjective φ)

theorem section_p (hn : 1 ≤ n) (ht : IsPGroup p T) :
    SupportedCopies (R := Zp p) (J := T)
      (A := ↥(invariants (Norms.sub (lieRep (Zp p) n) H) φ))
      p (quotientLie (Zp p) φ hφ) := by
  let P : Sylow p H := Classical.arbitrary _
  let ρ := Norms.sub (lieRep (Zp p) n) H
  let e := Marks.flat P.toSubgroup
  let ψ := φ.comp P.toSubgroup.subtype
  have hs := sylow_surjective φ hφ P ht
  let π := ψ.comp e.symm.toMonoidHom
  have hπ : Function.Surjective π := hs.comp e.symm.surjective
  let J := P.toSubgroup.map H.subtype
  have eq : ∀ g, π (e g) = ψ g := fun g => congrArg ψ (e.symm_apply_apply g)
  have hr : ∀ g, Norms.sub (lieRep (Zp p) n) J (e g) = Norms.sub ρ P.toSubgroup g :=
    fun _ => rfl
  have hd := pgroup π hπ hn (P.isPGroup.map H.subtype)
  have hm := cover (Norms.sub ρ P.toSubgroup) (Norms.sub (lieRep (Zp p) n) J)
    ψ π hs hπ e eq hr hd
  exact cut ht (sylow φ hφ P ht ρ) hm

theorem decomposes (hn : 1 ≤ n) (ht : IsPGroup p T) :
    ByRestriction (A := ↥(invariants (Norms.sub (lieRep (Zp p) n) H) φ))
      (R := Zp p) (G := T) (PrimeLine.B p) (quotientLie (Zp p) φ hφ) :=
  by_restriction (section_p φ hφ hn ht)

end Deflation

end LieVertices

end
end CommutingLifts
