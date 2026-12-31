module
public import CommutingLifts.LieVerticesDeflationPreimage

/-!
# The square of surjections and inclusions induces a literal identification of fixed modules.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Smith IndFixed
namespace Deflation

variable {G T J : Type} [Group G] [Group T] [Group J] {H : Subgroup G}
    (φ : H →* T) (hφ : Function.Surjective φ) (i : J →* T) (hi : Function.Injective i)

variable {A R : Type} [CommRing R] [AddCommGroup A] [Module R A] (ρ : Rep R G A)

theorem pull_eq :
    invariants (Norms.sub ρ H) φ = invariants (Norms.sub ρ (pre φ i)) (onto φ i hi) := by
  ext x
  constructor
  · intro hx k
    have h : into φ i k.val ∈ φ.ker := MonoidHom.mem_ker.mpr
      ((square φ i hi k.val).symm.trans
        ((congrArg i (MonoidHom.mem_ker.mp k.property)).trans (map_one i)))
    exact hx (⟨into φ i k.val,h⟩ : φ.ker)
  · intro hx k
    obtain ⟨u,hu,hv⟩ := select φ i hi k.val 1
      ((MonoidHom.mem_ker.mp k.property).trans (map_one i).symm)
    change Norms.sub ρ H k.val x = x
    rw [← hu]
    exact hx (⟨u,MonoidHom.mem_ker.mpr hv⟩ : (onto φ i hi).ker)

def pull (hi : Function.Injective i) :
    invariants (Norms.sub ρ H) φ ≃ₗ[R] invariants (Norms.sub ρ (pre φ i)) (onto φ i hi) :=
  LinearEquiv.ofEq _ _ (pull_eq φ i hi ρ)

theorem pull_move (t : J) (x : invariants (Norms.sub ρ H) φ) :
    pull φ i ρ hi (deflate (Norms.sub ρ H) φ hφ (i t) x) =
      deflate (Norms.sub ρ (pre φ i)) (onto φ i hi) (surj φ hφ i hi) t (pull φ i ρ hi x) := by
  obtain ⟨g,rfl⟩ := surj φ hφ i hi t
  apply Subtype.ext
  unfold pull
  rw [Relative.Affine.value_eq,square,deflate_move,deflate_move,Relative.Affine.value_eq]
  rfl

def pullFactors {I : Type} {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {τ : ∀ i, Rep R J (N i)} (hi : Function.Injective i)
    (D : Components (deflate (Norms.sub ρ (pre φ i)) (onto φ i hi) (surj φ hφ i hi)) τ) :
    Components ((deflate (Norms.sub ρ H) φ hφ).comp i) τ where
  e := (pull φ i ρ hi).trans D.e
  move g x j := by
    rw [LinearEquiv.trans_apply, MonoidHom.comp_apply, pull_move φ hφ i hi ρ, D.move]; rfl

end Deflation

end LieVertices

end
end CommutingLifts
