module
public import CommutingLifts.LieVerticesStableHomRegular

/-!
# Right multiplication on equivariant maps models the dual of the group algebra operator.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MonoidAlgebra Smith Norms
namespace StableHom

variable {R G M V : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (ρ : Representation R G M)
variable (w : A R G)

def includeMaps : maps ρ (action w) →ₗ[R] maps ρ (regular R G) where
  toFun f := ⟨(ideal w).subtype.comp f.val,belongs ρ _ fun g x =>
    congrArg Subtype.val (move ρ f g x)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem include_injective : Function.Injective (includeMaps ρ w) := by
  intro f g h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun a : maps ρ (regular R G) => a.val x) h

def access : maps ρ (action w) →ₗ[R] Dual R M := (read ρ).comp (includeMaps ρ w)

theorem access_injective : Function.Injective (access ρ w) :=
  (read_injective ρ).comp (include_injective ρ w)

def multiply (a : maps ρ (regular R G)) : maps ρ (action w) :=
  ⟨(right w).rangeRestrict.comp a.val,belongs ρ _ fun g x => by
    apply Subtype.ext
    change right w (a.val (ρ g x)) = regular R G g (right w (a.val x))
    rw [move,right_commutes]⟩

theorem evaluate_right (a : maps ρ (regular R G)) (x : M) :
    (a.val x * w).coeff 1 = read ρ a (ρ.asAlgebraHom w x) := by
  induction w using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of,of_apply,coeff_mul_single_apply,one_mul,mul_one,
      recover,inv_inv]
  | add u v hu hv => rw [mul_add,coeff_add,add_apply,map_add,LinearMap.add_apply,map_add,hu,hv]
  | smul r v hv =>
    rw [mul_smul_comm,coeff_smul,_root_.smul_apply,map_smul,LinearMap.smul_apply,map_smul,hv]

theorem access_multiply (a : maps ρ (regular R G)) :
    access ρ w (multiply ρ w a) = (ρ.asAlgebraHom w).dualMap (read ρ a) :=
  LinearMap.ext (evaluate_right ρ w a)

end StableHom

end LieVertices

end
end CommutingLifts
