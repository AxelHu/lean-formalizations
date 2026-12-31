module

public import CommutingLifts.LieVerticesSmithTranspose

/-!
# The two matrices and their scalar changes

Both module conventions are included. The left action uses g⁻¹
in the pullback formula. In characteristic two the two choices
of sign give the same scalar, for every group element separately.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Signs Submodule

inductive Side where
  | left
  | right

variable {G X : Type} [Group G] [MulAction G X]

def Side.index (u : Side) (g : G) : G :=
  match u with
  | .left => g⁻¹
  | .right => g

def operator (u : Side) (s : Signs G X) (R : Type) [CommRing R] :
    A ℤ G →ₗ[ℤ] End R (X → R) :=
  match u with
  | .left => s.push R
  | .right => s.pull R

variable (u : Side) (s : Signs G X) (K : Type) [Field K]

theorem operator_basis (R : Type) [CommRing R] (g : G) :
    operator u s R (of ℤ G g) = s.step R (u.index g) := by
  cases u with
  | left => exact push_basis _ _ _
  | right => exact pull_basis _ _ _

def vectorCast (K X : Type) [Field K] : (X → ℤ) →ₗ[ℤ] (X → K) where
  toFun v x := v x
  map_add' v w := by ext; simp
  map_smul' r v := by ext; simp

theorem vectorCast_basis [Fintype X] (x : X) :
    vectorCast K X (Pi.basisFun ℤ X x) = Pi.basisFun K X x := by
  funext y
  rw [Pi.basisFun_apply,Pi.basisFun_apply]
  by_cases h : y = x <;> simp [vectorCast,h]

theorem vector_extension (X : Type) [Fintype X] : Extension K (vectorCast K X) := by
  constructor
  · rw [← (Pi.basisFun K X).span_eq]
    apply span_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨_,vectorCast_basis K x⟩
  · rw [finrank_eq_card_basis (Pi.basisFun ℤ X),finrank_eq_card_basis (Pi.basisFun K X)]

theorem operator_extension (w : A ℤ G) (v : X → ℤ) :
    operator u s K w (vectorCast K X v) = vectorCast K X (operator u s ℤ w v) := by
  induction w using MonoidAlgebra.induction_on with
  | of g =>
    rw [operator_basis,operator_basis]
    funext x
    simp [step_apply,vectorCast]
  | add a b ha hb => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
      map_add,ha,hb]
  | smul r a ha => rw [map_zsmul,map_zsmul,LinearMap.smul_apply,LinearMap.smul_apply,
      map_zsmul,ha]

theorem unsigned_mod_two [CharP K 2] (w : A ℤ G) :
    operator u s K w = operator u (plain G X) K w := by
  induction w using MonoidAlgebra.induction_on with
  | of g =>
    rw [operator_basis,operator_basis]
    apply LinearMap.ext
    intro v
    funext x
    rw [step_apply,plain_apply]
    rcases s.alternatives (u.index g) x with h | h <;> simp [h,CharTwo.neg_eq]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | smul r a ha => rw [map_smul,map_smul,ha]

end
end CommutingLifts.LieVertices.Smith
