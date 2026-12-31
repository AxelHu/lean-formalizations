module

public import CommutingLifts.LieVerticesSmithTheorem

/-!
# Identification with a group algebra action

In a signed basis the left action really is the linear extension
of the signed basis permutations. The right action is its matrix
transpose. This also identifies scalar extension of the integral
group-ring element with the corresponding field-valued action.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra

namespace Signs

variable {G X V : Type} [Group G] [MulAction G X] (s : Signs G X)

def representation (R : Type) [CommRing R] : Representation R G (X → R) where
  toFun g := s.step R g⁻¹
  map_one' := by rw [inv_one,step_one]
  map_mul' g h := by rw [mul_inv_rev,step_mul]

theorem integer_action (w : A ℤ G) :
    (s.representation ℤ).asAlgebraHom w = s.push ℤ w := by
  induction w using MonoidAlgebra.induction_on with
  | of g => rw [Representation.asAlgebraHom_of,push_basis]; rfl
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | smul r a ha => rw [map_zsmul,map_zsmul,ha]

theorem field_action (K : Type) [Field K] (w : A ℤ G) :
    (s.representation K).asAlgebraHom (coeffMap K G w) = s.push K w := by
  induction w using MonoidAlgebra.induction_on with
  | of g =>
    rw [push_basis,of_apply,coeffMap,mapRingHom_single,map_one,
      ← of_apply,Representation.asAlgebraHom_of]
    rfl
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | smul r a ha => rw [map_zsmul,map_zsmul,map_zsmul,ha]

variable [Fintype X]

theorem permutes (R : Type) [CommRing R] (g : G) (x : X) :
    s.representation R g (Pi.basisFun R X x) =
      (s.sign g x).val • Pi.basisFun R X (g • x) := by
  funext y
  change s.step R g⁻¹ _ y = _
  rw [step_apply,Pi.basisFun_apply,Pi.basisFun_apply,Pi.smul_apply,
    Pi.single_apply,Pi.single_apply]
  by_cases hy : y = g • x
  · subst y
    rw [s.inverse,inv_smul_smul]
    simp
  · have h : g⁻¹ • y ≠ x := fun he => hy ((smul_inv_smul g y).symm.trans
      (congrArg (fun z => g • z) he))
    rw [ite_eq_right h,ite_eq_right hy,smul_zero,smul_zero]

variable [AddCommGroup V] (ρ : Representation ℤ G V) (b : Basis X ℤ V)
    (hs : ∀ (g : G) (x : X), ρ g (b x) = (s.sign g x).val • b (g • x))

theorem to_basis (x : X) : b.equivFun (b x) = Pi.basisFun ℤ X x := by
  funext y
  rw [Basis.equivFun_self,Pi.basisFun_apply,Pi.single_apply]
  by_cases h : x = y
  · subst y; simp
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

include hs in
theorem matrix_in_basis (w : A ℤ G) :
    b.equivFun.toLinearMap.comp (ρ.asAlgebraHom w) =
      (s.push ℤ w).comp b.equivFun.toLinearMap := by
  induction w using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of,push_basis]
    apply b.ext
    intro x
    change b.equivFun (ρ g (b x)) = s.representation ℤ g (b.equivFun (b x))
    rw [hs,map_smul,to_basis,to_basis,permutes]
  | add a b ha hb =>
    rw [map_add,map_add,LinearMap.comp_add,LinearMap.add_comp,ha,hb]
  | smul r a ha =>
    rw [map_smul,map_smul,LinearMap.comp_smul,LinearMap.smul_comp,ha]

end Signs

end
end CommutingLifts.LieVertices.Smith
