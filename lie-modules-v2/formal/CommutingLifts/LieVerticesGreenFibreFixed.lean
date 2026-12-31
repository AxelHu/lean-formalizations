module
public import CommutingLifts.LieVerticesGreenSingleFlat
public import CommutingLifts.LieVerticesGreenDegrees

/-!
# Delete the unique translation-fixed affine flag, with no differential sign change.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Equiv
open Flags Flags.Symmetry Flags.Partition.Normal
open scoped Flags.Boolean Flags.Symmetry Flags.Flat
namespace Green

variable {X : Type} [Fintype X] [DecidableEq X] {P : Subgroup (Perm X)} {p : ℕ}
    [Fact p.Prime] (h : Source.Elementary P p) (B : Grid P X)
    (K : Type) [Field K] [CharP K p]

local notation "A" => AffineSubspace (ZMod p) (Additive P)
local notation "J" => Full (Set X)
local notation "Z" => Full (Set X) × Full (AffineSubspace (ZMod p) (Additive P))

omit [Fintype X] [DecidableEq X] in
theorem bool_restrict (g : P) (v : J) : g • v = g.val • v :=
  same_action g g.val (fun _ : Set X => rfl) v

def delete :
    letI := h.abelian
    letI := h.vector
    letI := h.action.symmetry (ZMod p)
    fixedPoints P J ≃ fixedPoints (⊤ : Subgroup P) Z := by
  let := h.abelian
  let := h.vector
  let := h.action.symmetry (ZMod p)
  refine {
    toFun v := ⟨(v.val,ends A),fun g => Prod.ext
      ((bool_restrict g.val v.val).trans (v.property g.val)) (fixed_ends g.val)⟩
    invFun v := ⟨v.val.1,fun g =>
      (bool_restrict g _).symm.trans
        (congrArg Prod.fst (v.property (⟨g,Subgroup.mem_top g⟩ : (⊤ : Subgroup P))))⟩
    left_inv _ := rfl
    right_inv v := ?_ }
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact (flat_end (R := ZMod p) h.action (fun y => ⟨y.toMul,rfl⟩) v.val.2
    (fun g => congrArg Prod.snd (v.property (⟨g,Subgroup.mem_top g⟩ : (⊤ : Subgroup P))))).symm

open scoped Kronecker
omit [DecidableEq X] [CharP K p] in
theorem delete_entry :
    letI := h.abelian
    letI := h.vector
    letI := h.action.symmetry (ZMod p)
    ∀ i j : fixedPoints P J,
      restriction (⊤ : Subgroup P) (fibre h K).d (delete h i) (delete h j) =
        BooleanSign.fixedMatrix P X K i j := by
  let := h.abelian
  let := h.vector
  let := h.action.symmetry (ZMod p)
  let c := up P (Set X) K
  let b := Symmetry.down P A K
  have zero : b.d (ends A) (ends A) = 0 := b.step _ _ (by omega)
  intro i j
  change Box.total c.w c.d b.d (i.val,ends A) (j.val,ends A) = c.d i.val j.val
  simp only [Box.total,Matrix.add_apply,Matrix.kronecker_apply,Matrix.one_apply,ite_true,
    mul_one,zero,mul_zero,add_zero]

end Green

end LieVertices

end
end CommutingLifts
