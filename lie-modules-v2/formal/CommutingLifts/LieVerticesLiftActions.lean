module
public import CommutingLifts.LieVerticesLiftBase

/-!
# Integral permutation action on homology and the natural comparison on changing scalars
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

open MulAction
variable {G : Type} [Group G] [MulAction G X]
    (hd : ∀ (g : G) i j, d (g • i) (g • j) = d i j)


def rotate (R : Type) [CommRing R] (g : G) : End R (X → R) where
  toFun x i := x (g⁻¹ • i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hd in
theorem rotation (g : G) (x : X → R) :
    d *ᵥ rotate R g x = rotate R g (d *ᵥ x) := by
  funext i
  change (∑ k, d i k * x (g⁻¹ • k)) = ∑ k, d (g⁻¹ • i) k * x k
  rw [← Equiv.sum_comp (toPerm (β := X) g) (fun k => d i k * x (g⁻¹ • k))]
  apply sum_congr rfl
  intro k _
  change d i (g • k) * x (g⁻¹ • g • k) = _
  have h := hd g (g⁻¹ • i) k
  rw [smul_inv_smul] at h
  rw [h,inv_smul_smul]

def move (g : G) : End R (Z d) :=
  ((rotate R g).comp (Z d).subtype).codRestrict _ (by
    intro v
    change d *ᵥ rotate R g v.val = 0
    rw [rotation hd,show d *ᵥ v.val = 0 from v.property,map_zero])

def action : Representation R G (H d) where
  toFun g := Submodule.mapQ _ _ (move hd g) (by
    intro v hv
    obtain ⟨x,hx⟩ := (show v.val ∈ d.mulVecLin.range from hv)
    change rotate R g v.val ∈ d.mulVecLin.range
    rw [← hx]
    exact ⟨_,rotation hd g x⟩)
  map_one' := by
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := (boundaries d).mkQ_surjective y
    apply congrArg (q d)
    apply Subtype.ext
    funext i
    change v.val ((1 : G)⁻¹ • i) = v.val i
    rw [inv_one,one_smul]
  map_mul' g t := by
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := (boundaries d).mkQ_surjective y
    apply congrArg (q d)
    apply Subtype.ext
    funext i
    change v.val ((g*t)⁻¹ • i) = v.val (t⁻¹ • g⁻¹ • i)
    rw [_root_.mul_inv_rev,mul_smul]

theorem action_at (g : G) (v : Z d) :
    action hd g (q d v) = q d (move hd g v) := rfl

variable [DecidableEq X] (S : Type) [CommRing S] [Algebra R S]

include hd in
theorem over_stable (g : G) (i j : X) :
    over S d (g • i) (g • j) = over S d i j := congrArg (algebraMap R S) (hd g i j)

theorem move_base (g : G) (v : H d) :
    onH S d (action hd g v) = action (over_stable hd S) g (onH S d v) := by
  obtain ⟨x,rfl⟩ := (boundaries d).mkQ_surjective v
  rfl

end HomotopyLift

end LieVertices

end
end CommutingLifts
