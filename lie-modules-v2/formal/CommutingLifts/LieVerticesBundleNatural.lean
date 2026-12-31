module
public import CommutingLifts.LieVerticesBundleNorm

/-!
# Naturality of a homology coordinate on all elements preserving its basis block
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Bundle

variable {I Z K : Type} {Y : I → Type} [Field K] [Fintype I] [Fintype Z]
    [∀ i, Fintype (Y i)] {D : Matrix Z Z K} {d : ∀ i, Matrix (Y i) (Y i) K}

section
variable {A : Type} [Group A] [DecidableEq Z]

theorem rotate_class (π : A →* Equiv.Perm Z)
    (h : ∀ g i j, D (π g i) (π g j) = D i j) (sq : D*D = 0)
    (r : Retraction (lin D)) (g : A) {v : Z → K} (hv : lin D v = 0) :
    rho π h sq g (r.π v) = r.π (Move.forward K (π g) v) := by
  have hy : lin D (Move.forward K (π g) v) = 0 :=
    (Move.intertwine (π g) (h g) v).trans ((congrArg _ hv).trans (map_zero _))
  let x : LinearMap.ker (lin D) := ⟨v,hv⟩
  let y : LinearMap.ker (lin D) := ⟨_,hy⟩
  rw [Move.rho_eq]
  change Move.hom (π g) (h g) (r.π x.val) = r.π y.val
  rw [r.descends,r.descends]
  exact Move.transport _ _ x y (fun i => Move.at_image _ v i)

end

namespace Blocks
variable [DecidableEq Z] [∀ i, DecidableEq (Y i)] (a : Blocks D d)
    (r : Retraction (lin D)) (s : ∀ i, Retraction (lin (d i)))

theorem natural {A B : Type} [Group A] [Group B] (i : I)
    (π : A →* Equiv.Perm Z) (σ : B →* Equiv.Perm (Y i))
    (h : ∀ g x y, D (π g x) (π g y) = D x y)
    (t : ∀ g x y, d i (σ g x) (σ g y) = d i x y)
    (sq : D*D = 0) (sq' : d i*d i = 0) (g : A) (b : B)
    (conj : ∀ x, π g (a.e ⟨i,x⟩) = a.e ⟨i,σ b x⟩) (v : Homology (lin D)) :
    a.project r s (rho π h sq g v) i =
      rho σ t sq' b (a.project r s v i) := by
  have hyp (u : Z → K) (hu : lin D u = 0) :
      a.project r s (rho π h sq g (r.π u)) i =
        rho σ t sq' b (a.project r s (r.π u) i) := by
    have hw : lin D (Move.forward K (π g) u) = 0 :=
      (Move.intertwine (π g) (h g) u).trans ((congrArg _ hu).trans (map_zero _))
    rw [rotate_class _ _ _ r g hu,a.evaluate _ _ _ hw,a.evaluate _ _ _ hu,
      rotate_class _ _ _ _ b (a.cycle.mp hu i)]
    apply congrArg (s i).π
    funext y
    obtain ⟨x,rfl⟩ := (σ b).surjective y
    change Move.forward K (π g) u (a.e ⟨i,σ b x⟩) = _
    rw [← conj,Move.at_image,Move.at_image]
    rfl
  simpa only [r.retract] using hyp _ (r.closed v)

end Blocks
end Bundle

end LieVertices

end
end CommutingLifts
