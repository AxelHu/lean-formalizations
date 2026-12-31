module

public import CommutingLifts.LieVerticesMapInduceBase

/-!
# Induction in the covariant function model commutes with base change
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {G B C : Type} [Group G] {P : Subgroup G}
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [Module S C]
    [IsScalarTower R S C] (σ : Representation R P B) (τ : Representation S P C)
    (b : B →ₗ[R] C) (hb : ∀ t x, b (σ t x) = τ t (b x))

def changeOne : induced σ →ₗ[R] induced τ where
  toFun := induce σ τ (b.restrictScalars ℤ) hb
  map_add' _ _ := map_add _ _ _
  map_smul' r x := by
    apply Subtype.ext
    funext t
    exact map_smul b r (x.val t)

@[simp] theorem changeOne_apply (x : induced σ) (t : G) :
    (changeOne σ τ b hb x).val t = b (x.val t) := rfl

theorem changeOne_move (t : G) (x : induced σ) :
    changeOne σ τ b hb (act σ t x) = act τ t (changeOne σ τ b hb x) := rfl

theorem base_one [Fintype G] (h : IsBaseChange S b) :
    IsBaseChange S (changeOne σ τ b hb) := by
  have hu := base_pi (f := fun _ : G ⧸ P => b) (fun _ => h)
  refine (IsBaseChange.iff_of_equiv_comm (coordinates σ) (coordinates τ)
    (f := changeOne σ τ b hb) (f' := LinearMap.piMap (fun _ : G ⧸ P => b)) ?_).mpr hu
  exact LinearMap.ext fun _ => rfl

end
end CommutingLifts.LieVertices.MapInduce
