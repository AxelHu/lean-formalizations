module
public import CommutingLifts.LieVerticesSpreadResidue

/-!
# The trivial-kernel specialization restricts the original coefficient module itself.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Norms Deflation IndFixed Higher
namespace TransferZero

variable {R G J M : Type} [CommRing R] [Group G] [Group J] [Fintype J] [AddCommGroup M]
    [Module R M] {p : ℕ} [Fact p.Prime] (ρ : Rep R G M)

def fill : M ≃ₗ[R] invariants ρ (MonoidHom.id G) where
  toFun x := ⟨x,by
    intro k
    change ρ k.val x = x
    rw [show k.val = 1 from k.property,map_one,one_apply_eq_self]⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fill_move (g : G) (x : M) :
    fill ρ (ρ g x) = deflate ρ (MonoidHom.id G) Function.surjective_id g (fill ρ x) :=
  Subtype.ext (deflate_move ρ (MonoidHom.id G) Function.surjective_id g (fill ρ x)).symm

theorem relabel (i : J →* G)
    (d : SupportedCopies (R := R) (J := J) (A := ↥(invariants ρ (MonoidHom.id G)))
      p ((deflate ρ (MonoidHom.id G) Function.surjective_id).comp i)) :
    SupportedCopies (R := R) (J := J) (A := M) p (ρ.comp i) := by
  obtain ⟨I,fi,Q,h,m,⟨D⟩⟩ := d
  refine ⟨I,fi,Q,h,m,⟨?_⟩⟩
  unfold LieLattice.copies InducedCopies at D ⊢
  refine ⟨(fill ρ).trans D.e,?_⟩
  intro g x j
  rw [LinearEquiv.trans_apply,MonoidHom.comp_apply,fill_move]
  exact D.move g _ j

variable {n : ℕ} {H : Subgroup (Sn n)}

theorem restrictions (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CharZero R]
    (hp : ¬IsUnit (p : R)) (hn : 1 ≤ n) (i : J →* H) (hi : Function.Injective i)
    (hj : IsPGroup p J) :
    SupportedCopies (R := R) (A := ↥(ideal (element R n))) (J := J) p
      ((Spread.model R H).comp i) :=
  relabel (Spread.model R H) i
    (Spread.local_section (MonoidHom.id H) Function.surjective_id i hi R hp hn hj)

end TransferZero

end LieVertices

end
end CommutingLifts
