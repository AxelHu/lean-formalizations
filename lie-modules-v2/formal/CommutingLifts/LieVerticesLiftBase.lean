module
public import CommutingLifts.LieVerticesLiftHomology

/-!
# The canonical map to homology after arbitrary change of coefficients
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Matrix
namespace HomotopyLift

variable {R X : Type} [CommRing R] {w : X → ℤ} {n j k : ℤ}

local notation "M" => Matrix X X R

variable [Fintype X] {d r : Matrix X X R}

variable [DecidableEq X] (S : Type) [CommRing S] [Algebra R S]

def entries : (X → R) →ₗ[R] (X → S) := (Algebra.linearMap R S).compLeft X

def over (d : M) := (algebraMap R S).mapMatrix d

theorem mul_vector (d : M) (x : X → R) :
    over S d *ᵥ entries S x = entries S (d *ᵥ x) := by
  funext i
  change ∑ j, algebraMap R S (d i j) * algebraMap R S (x j) =
    algebraMap R S (∑ j, d i j * x j)
  rw [map_sum]
  exact sum_congr rfl fun _ _ => (map_mul _ _ _).symm

def onZ (d : M) : Z d →ₗ[R] Z (over S d) :=
  ((entries S).comp (Z d).subtype).codRestrict ((Z (over S d)).restrictScalars R) (by
    intro v
    change over S d *ᵥ entries S v.val = 0
    rw [mul_vector,show d *ᵥ v.val = 0 from v.property,map_zero])

def onH (d : M) : H d →ₗ[R] H (over S d) :=
  (boundaries d).liftQ (((q (over S d)).restrictScalars R).comp (onZ S d)) (by
    intro v hv
    obtain ⟨x,hx⟩ := (show v.val ∈ d.mulVecLin.range from hv)
    change (boundaries (over S d)).mkQ (onZ S d v) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    change entries S v.val ∈ (over S d).mulVecLin.range
    exact ⟨entries S x,(mul_vector S d x).trans (congrArg (entries S) hx)⟩)

theorem onH_at (v : Z d) : onH S d (q d v) = q (over S d) (onZ S d v) := rfl

namespace Contraction
variable (c : Contraction w d n r)

theorem section_base (x : H d) :
    (c.change (algebraMap R S)).sectionMap (onH S d x) = entries S (c.sectionMap x) := by
  obtain ⟨v,rfl⟩ := (boundaries d).mkQ_surjective x
  exact mul_vector S r v.val

theorem proj_base (x : X → R) :
    (c.change (algebraMap R S)).proj (entries S x) = onH S d (c.proj x) := by
  exact congrArg (q (over S d)) (Subtype.ext (mul_vector S r x))

include c in
theorem base : IsBaseChange S (onH S d) := by
  have h : IsBaseChange S (entries (R := R) (X := X) S) :=
    IsBaseChange.finitePow X (IsBaseChange.linearMap R S)
  let c' := c.change (algebraMap R S)
  exact NormChange.base_of_split h (onH S d) c.sectionMap c.proj c'.sectionMap c.proj c'.proj
    c.left c'.onto (section_base S c) (proj_base S c)

end Contraction
end HomotopyLift

end LieVertices

end
end CommutingLifts
