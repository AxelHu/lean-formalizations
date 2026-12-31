module
public import CommutingLifts.LieVerticesDeflationInduce

/-!
# Presenting a quotient via isomorphic covering groups gives identical invariant vectors.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Smith IndFixed Dynkin
namespace Deflation

variable {G T J : Type} [Group G] [Group T] [Group J] {A R : Type} [CommRing R]
    [AddCommGroup A] [Module R A] (ρ : Rep R G A) (σ : Rep R J A)
    (φ : G →* T) (ψ : J →* T) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (e : G ≃* J) (he : ∀ g, ψ (e g) = φ g) (ha : ∀ g, σ (e g) = ρ g)

include he ha in
theorem same_submodule : invariants ρ φ = invariants σ ψ := by
  ext x
  constructor
  · intro hx k
    obtain ⟨g,hg⟩ := e.surjective k.val
    have h : g ∈ φ.ker := MonoidHom.mem_ker.mpr
      ((he g).symm.trans ((congrArg ψ hg).trans (MonoidHom.mem_ker.mp k.property)))
    change σ k.val x = x
    rw [← hg,ha]
    exact hx (⟨g,h⟩ : φ.ker)
  · intro hx k
    have h : e k.val ∈ ψ.ker := MonoidHom.mem_ker.mpr
      ((he _).trans (MonoidHom.mem_ker.mp k.property))
    change ρ k.val x = x
    rw [← ha]
    exact hx (⟨e k.val,h⟩ : ψ.ker)

def identify (he : ∀ g, ψ (e g) = φ g) (ha : ∀ g, σ (e g) = ρ g) :
    invariants ρ φ ≃ₗ[R] invariants σ ψ :=
  LinearEquiv.ofEq _ _ (same_submodule ρ σ φ ψ e he ha)

theorem identify_move (t : T) (x : invariants ρ φ) :
    identify ρ σ φ ψ e he ha (deflate ρ φ hφ t x) =
      deflate σ ψ hψ t (identify ρ σ φ ψ e he ha x) := by
  obtain ⟨g,rfl⟩ := hφ t
  apply Subtype.ext
  unfold identify
  rw [Relative.Affine.value_eq,deflate_move,← he,deflate_move,Relative.Affine.value_eq,ha]

def matchFactors {I : Type} {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {τ : ∀ i, Rep R T (N i)} (he : ∀ g, ψ (e g) = φ g) (ha : ∀ g, σ (e g) = ρ g)
    (D : Components (deflate σ ψ hψ) τ) : Components (deflate ρ φ hφ) τ where
  e := (identify ρ σ φ ψ e he ha).trans D.e
  move g x i := by rw [LinearEquiv.trans_apply,identify_move ρ σ φ ψ hφ hψ e he ha,D.move]; rfl

end Deflation

end LieVertices

end
end CommutingLifts
