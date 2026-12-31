module

public import CommutingLifts.LieVerticesHigherCosets

/-!
# The actual permutation lattice tensored with the inflated coefficient module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Line

variable {G B : Type} [Group G] [CommGroup B]

open TensorProduct

variable {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (φ : G →* B) (ρ : Rep R G A)

/-- Functions on the finite coset set form the permutation lattice,
with the usual left translation action. -/
def permutation (R : Type) [CommRing R] (φ : G →* B) : Rep R (G × B) (Cosets φ → R) where
  toFun g := {
    toFun := fun x q => x (g⁻¹ • q)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun x => funext fun q => by
    change x ((1 : G × B)⁻¹ • q) = x q
    rw [inv_one,one_smul]
  map_mul' g h := LinearMap.ext fun x => funext fun q => by
    change x ((g*h)⁻¹ • q) = x (h⁻¹ • g⁻¹ • q)
    rw [mul_inv_rev,mul_smul]

abbrev Summand (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (φ : G →* B) :=
  (Cosets φ → R) ⊗[R] A

abbrev summand := (permutation R φ).tprod (inflated ρ B)

variable [Fintype B]

@[instance_reducible] def finiteCosets : Fintype (Cosets φ) := Fintype.ofEquiv B (coord φ)

def coordinates (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (φ : G →* B) :
    Summand R A φ ≃ₗ[R] (B → A) := by
  letI := finiteCosets φ
  exact ((TensorProduct.comm _ _ _).trans (TensorProduct.piScalarRight R R A (Cosets φ))).trans
    (LinearEquiv.funCongrLeft R A (coord φ))

theorem coordinates_pure (f : Cosets φ → R) (x : A) (b : B) :
    coordinates R A φ (f ⊗ₜ[R] x) b = f (coord φ b) • x := rfl

theorem coordinates_move (g : G × B) (v : Summand R A φ) (b : B) :
    coordinates R A φ (summand φ ρ g v) b =
      ρ g.1 (coordinates R A φ v (b * label φ g)) := by
  induction v using TensorProduct.inductionOn with
  | tmul f x =>
    change coordinates R A φ ((permutation R φ g f) ⊗ₜ[R] (ρ g.1 x)) b = _
    rw [coordinates_pure,coordinates_pure,map_smul]
    exact congrArg (fun q => f q • ρ g.1 x) (coord_move φ g b)
  | add v w hv hw =>
    rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,hv,hw,map_add]

end Line

end
end CommutingLifts.LieVertices.Higher
