module

public import CommutingLifts.LieVerticesAffineRegularScalar
public import CommutingLifts.LieVerticesAffineRegularTensor

/-!
# One integral regular basis through every change of coefficients
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module
open scoped TensorProduct

namespace Change

variable {G S X Y U V : Type} [Group G] [CommRing S]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
    [Module S U] [Module S V]
    {a : X →ₗ[ℤ] U} {b : Y →ₗ[ℤ] V}
    {ρ : Representation ℤ G X} {σ : Representation S G U}
    {τ : Representation ℤ G Y} {υ : Representation S G V}

theorem dual_move (ha : IsBaseChange S a) (he : ∀ g x, a (ρ g x) = σ g (a x))
    (g : G) (l : Dual ℤ X) : dual ha (ρ.dual g l) = σ.dual g (dual ha l) := by
  apply ha.algHom_ext
  intro x
  change dual ha (ρ.dual g l) (a x) = dual ha l (σ g⁻¹ (a x))
  rw [← he,dual_at,dual_at]
  rfl

theorem tensor_move (he : ∀ g x, a (ρ g x) = σ g (a x))
    (hk : ∀ g y, b (τ g y) = υ g (b y)) (g : G) (z : X ⊗[ℤ] Y) :
    tensor (S := S) a b (ρ.tprod τ g z) = σ.tprod υ g (tensor (S := S) a b z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [Representation.tprod_apply,TensorProduct.map_tmul,Representation.tprod_apply]
    refine (tensor_pure (S := S) (a := a) (b := b) (ρ g x) (τ g y)).trans ?_
    rw [he,hk]
    exact ((congrArg (TensorProduct.map (σ g) (υ g))
      (tensor_pure (S := S) (a := a) (b := b) x y)).trans
        (TensorProduct.map_tmul _ _ _ _)).symm
  | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add,map_add]

variable (S G : Type) [CommRing S] [Fintype G]

def cast : (G → ℤ) →ₗ[ℤ] (G → S) := LinearMap.piMap fun _ => Algebra.linearMap ℤ S

theorem cast_base : IsBaseChange S (cast S G) :=
  MapInduce.base_pi (M := fun _ => ℤ) (N := fun _ => S) (f := fun _ => Algebra.linearMap ℤ S)
    (fun _ => IsBaseChange.linearMap _ _)

end Change

namespace OrbitBasis

variable {G S X U : Type} [Group G] [Fintype G] [CommRing S]
    [AddCommGroup X] [AddCommGroup U] [Module ℤ X] [Module S U]
    {a : X →ₗ[ℤ] U}
    {ρ : Representation ℤ G X} (b : OrbitBasis ρ)
    (σ : Representation S G U) (ha : IsBaseChange S a)
    (he : ∀ g x, a (ρ g x) = σ g (a x))

def extend (he : ∀ g x, a (ρ g x) = σ g (a x)) : OrbitBasis σ where
  coord := MapInduce.baseEquiv ha (Change.cast_base S G) b.coord
  move := by
    intro g u t
    let e := MapInduce.baseEquiv ha (Change.cast_base S G) b.coord
    let proj (k : G) := (LinearMap.proj k : (G → S) →ₗ[S] S).comp e.toLinearMap
    have h : (proj t).comp (σ g) = proj (g⁻¹*t) := by
      apply ha.algHom_ext
      intro x
      change e (σ g (a x)) t = e (a x) (g⁻¹*t)
      rw [← he]
      unfold e
      rw [MapInduce.baseEquiv_apply,MapInduce.baseEquiv_apply]
      exact congrArg (algebraMap ℤ S) (b.move g x t)
    exact LinearMap.congr_fun h u

theorem extend_coeff (x : X) (t : G) :
    (b.extend σ ha he).coord (a x) t = (b.coord x t : S) := by
  exact congrFun (MapInduce.baseEquiv_apply ha (Change.cast_base S G) b.coord x) t

theorem extend_basis (g : G) :
    (b.extend σ ha he).basis g = a (b.basis g) := by
  let c := b.extend σ ha he
  apply c.regular.injective
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro t
  have hh : c.regular (c.basis g) = MonoidAlgebra.single g 1 := c.regular_basis g
  rw [hh,c.coeff]
  change _ = (b.extend σ ha he).coord _ _
  rw [b.extend_coeff,← b.coeff,b.regular_basis]
  simp [Finsupp.single_apply]

end OrbitBasis

end
end CommutingLifts.LieVertices.AffineRegular
