module
public import CommutingLifts.LieVerticesSpreadSaturated

/-!
# Integral group algebra scalar extension, compatible with the Dynkin operator on both sides.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin MonoidAlgebra
namespace Spread

variable (R : Type) [CommRing R] {G : Type} [Group G]

def group (G : Type) [Group G] : A ℤ G →+* A R G := mapRingHom G (Int.castRingHom R)

def coeff (G : Type) [Group G] : A ℤ G →ₗ[ℤ] A R G :=
  AddMonoidHom.toIntLinearMap (group R G).toAddMonoidHom

theorem of_group (g : G) : group R G (of ℤ G g) = of R G g := by
  unfold group
  rw [of_apply,of_apply,mapRingHom_single,map_one]

theorem group_base (G : Type) [Group G] : IsBaseChange R (coeff R G) := by
  apply MapInduce.base_of_basis (MonoidAlgebra.basis G ℤ) (MonoidAlgebra.basis G R)
  exact of_group R

theorem group_spans (G : Type) [Group G] : ⊤ ≤ Submodule.span R (Set.range (coeff R G)) := by
  rw [← (MonoidAlgebra.basis G R).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨g,rfl⟩
  exact ⟨of ℤ G g,of_group R g⟩

theorem product (n m : ℕ) :
    group R (Sn n) (initialProduct ℤ n m) = initialProduct R n m := by
  induction m with
  | zero => exact map_one _
  | succ m ih =>
    rw [initialProduct,map_mul,ih,map_sub,map_one,of_group,initialProduct]

theorem omega (n : ℕ) : group R (Sn n) (element ℤ n) = element R n :=
  product R n (n-1)

theorem coeff_right (n : ℕ) (x : A ℤ (Sn n)) :
    right (element R n) (coeff R _ x) = coeff R _ (right (element ℤ n) x) := by
  change group R _ x * _ = group R _ (x * _)
  rw [map_mul,omega]

end Spread

end LieVertices

end
end CommutingLifts
