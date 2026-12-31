module

public import CommutingLifts.LieVerticesHigherAdaptedTower

/-!
# The initial augmentation lattice from the rank-zero line recursion
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Ladder

variable (R B : Type) [CommRing R] [CommGroup B] [Fintype B]

def scalar : Rep R Unit R where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (one_mul _).symm

def firstLine : Unit × B ≃* B where
  toFun := Prod.snd
  invFun b := ((),b)
  left_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

abbrev plainSource := Character.source (1 : B →* Rˣ)

def copyLine : Character.kernel R B →ₗ[R] Line.Families Empty B R where
  toFun x _ := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lineSequence :
    Line.Sequence (fun _ : Option Empty => (1 : Unit →* B)) (scalar R)
      (Model.pull (firstLine B) (plainSource R B)) where
  i := copyLine R B
  injective := fun _ _ h => Subtype.ext (congrFun h none)
  equivariant := by
    intro g x
    funext i b
    change (1 : R) * x.val (b*g.2) = x.val (b * (g.2 * (1:B)⁻¹))
    rw [one_mul,inv_one,mul_one]
  exact := by
    intro y
    have he : Line.aug R Empty B R y = Character.aug (y none) := by
      change ∑ i, ∑ b, y i b = ∑ b, y none b
      rw [Fintype.sum_option]
      simp
    rw [he]
    constructor
    · intro h
      refine ⟨⟨y none,h⟩,funext fun i => ?_⟩
      exact congrArg y (Subsingleton.elim _ _)
    rintro ⟨x,rfl⟩
    exact x.property

def identifyLine : Relabel (Model.pull (firstLine B) (plainSource R B))
    (plainSource R B) := ⟨firstLine B,LinearEquiv.refl _ _,fun _ _ => rfl⟩

end Ladder

end
end CommutingLifts.LieVertices.Higher
