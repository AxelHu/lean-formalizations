module
public import CommutingLifts.LieVerticesLocalRank
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Fibre coordinates for a split epimorphism of groups and its two group rings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Fibre

/-- G is the larger group. Only the group section is specified. -/
structure Section (G H : Type) [Group G] [Group H] where
  pr : G →* H
  inc : H →* G
  split : ∀ h, pr (inc h) = h

namespace Section

open MonoidAlgebra Module Submodule

variable {K G H : Type} [Field K] [Group G] [Group H] (s : Section G H)

local notation "A" => MonoidAlgebra K G
local notation "R" => MonoidAlgebra K H

theorem inj : Function.Injective s.inc := Function.LeftInverse.injective s.split

def up (K : Type) [Field K] (s : Section G H) :
    MonoidAlgebra K H →ₐ[K] MonoidAlgebra K G := mapDomainAlgHom K K s.inc

def down (K : Type) [Field K] (s : Section G H) :
    MonoidAlgebra K G →ₐ[K] MonoidAlgebra K H := mapDomainAlgHom K K s.pr

theorem up_of (h : H) : s.up K (of K H h) = of K G (s.inc h) := by
  change mapDomain s.inc (single h (1 : K)) = single _ _
  rw [mapDomain_single]

theorem down_of (g : G) : s.down K (of K G g) = of K H (s.pr g) := by
  change mapDomain s.pr (single g (1 : K)) = single _ _
  rw [mapDomain_single]

theorem left (r : R) : s.down K (s.up K r) = r := by
  induction r using MonoidAlgebra.induction_on with
  | of h => rw [up_of,down_of,s.split]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | smul a b h => rw [map_smul,map_smul,h]

def sliceG (g : G) (a : A) : R :=
  comapDomain (fun h => g * s.inc h) (fun _ _ e => s.inj (mul_left_cancel e)) a

theorem read_slice (g : G) (a : A) (h : H) :
    (s.sliceG g a).coeff h = a.coeff (g * s.inc h) := rfl

theorem lift_product (a : A) (r : R) (g : G) :
    s.sliceG g (a * s.up K r) = s.sliceG g a * r := by
  induction r using MonoidAlgebra.induction_on with
  | of h =>
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro t
    rw [read_slice,up_of,of_apply,coeff_mul_single_apply,of_apply,coeff_mul_single_apply,
      read_slice,map_mul s.inc,map_inv s.inc,mul_assoc]
  | add x y hx hy =>
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro t
    rw [map_add,mul_add,mul_add,read_slice,coeff_add,coeff_add,_root_.add_apply,
      _root_.add_apply,← hx,← hy,read_slice,read_slice]
  | smul r x h =>
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro t
    rw [map_smul,mul_smul_comm,mul_smul_comm,read_slice,coeff_smul,coeff_smul,
      _root_.smul_apply,_root_.smul_apply,← h,read_slice]

theorem annihilator (a : A) (w v : R)
    (h : ∀ b : R, b * w = 0 → b * v = 0) (ha : a * s.up K w = 0) :
    a * s.up K v = 0 := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  have hb : s.sliceG g a * w = 0 := by
    rw [← s.lift_product,ha]
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro t
    rw [read_slice]
    rfl
  have he := h (s.sliceG g a) hb
  rw [← s.lift_product] at he
  have hx := congrArg (fun r : R => r.coeff 1) he
  rw [s.read_slice,map_one s.inc,mul_one] at hx
  exact hx

end Section
end Fibre

end LieVertices

end
end CommutingLifts
