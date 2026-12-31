module
public import CommutingLifts.LieVerticesDetectionMap

/-!
# A fixed-set splitting is a one-sided inverse modulo proper-subgroup traces.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MulAction Matrix FlagAction
namespace Detection

variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y]
    [Field K] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {P Q : Subgroup G} {p : ℕ} [Fact p.Prime] [CharP K p]

attribute [local instance] FlagAction.action

local notation "C" => X ⊕ Y
local notation "Z" => Matrix (X ⊕ Y) (X ⊕ Y) K


variable [Fintype G] {f : Matrix Y X K} (hp : IsPGroup p P) (h : Intertwines P f)

include hp h in
theorem left_cut (hi : Function.Injective ((part P f).mulVecLin)) :
    ∃ s : invariantRing P Z, Small P (source X Y K - s.val * arrow f) := by
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  let w := toLin'.symm l
  have hw : w * part P f = 1 := by
    apply toLin'.injective
    change mulVecLin (w * part P f) = mulVecLin (1 : Matrix (fixedPoints P X) (fixedPoints P X) K)
    rw [mulVecLin_mul,mulVecLin_one,show w.mulVecLin = l from toLin'.apply_symm_apply l,hl]
  obtain ⟨s,hs⟩ := board_onto (K := K) (X := X) (Y := Y) hp
    (fromBlocks 0 w 0 0)
  let v : invariantRing P Z := ⟨source X Y K,source_invariant⟩
  let a : invariantRing P Z := ⟨arrow f,arrow_invariant h⟩
  refine ⟨s,board_zero hp (v-s*a) ?_⟩
  rw [map_sub,map_mul,sub_eq_zero,hs,pick_source,pick_arrow hp h]
  simp [arrow,source,fromBlocks_multiply,hw]

include hp h in
theorem right_cut (hi : Function.Surjective ((part P f).mulVecLin)) :
    ∃ s : invariantRing P Z, Small P (target X Y K - arrow f * s.val) := by
  obtain ⟨l,hl⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hi)
  let w := toLin'.symm l
  have hw : part P f * w = 1 := by
    apply toLin'.injective
    change mulVecLin (part P f * w) = mulVecLin (1 : Matrix (fixedPoints P Y) (fixedPoints P Y) K)
    rw [mulVecLin_mul,mulVecLin_one,show w.mulVecLin = l from toLin'.apply_symm_apply l,hl]
  obtain ⟨s,hs⟩ := board_onto (K := K) (X := X) (Y := Y) hp
    (fromBlocks 0 w 0 0)
  let v : invariantRing P Z := ⟨target X Y K,target_invariant⟩
  let a : invariantRing P Z := ⟨arrow f,arrow_invariant h⟩
  refine ⟨s,board_zero hp (v-a*s) ?_⟩
  rw [map_sub,map_mul,sub_eq_zero,hs,pick_target,pick_arrow hp h]
  simp [arrow,target,fromBlocks_multiply,hw]

end Detection

end LieVertices

end
end CommutingLifts
