module
public import CommutingLifts.LieVerticesJointLabel

/-!
# A simultaneous model for two complexes using their common degree only at the tested subgroups
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction ChainPass Matrix MulAction
namespace Joint

variable {G X Y Z K : Type} [Group G] [Field K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

variable {A : Data G K X} {B : Data G K Y} {C : Data G K Z}

open Box
namespace Data

def sum (A : Data G K X) (B : Data G K Y) : Data G K (X ⊕ Y) where
  d := Box.blocks A.d B.d
  ρ :=
    { toFun := fun g => Box.blocks (A.ρ g) (B.ρ g)
      map_one' := by rw [map_one,map_one,Box.blocks,fromBlocks_one]
      map_mul' := by intro g h; rw [blocks_mul,map_mul,map_mul] }
  comm g := by
    change Box.blocks A.d B.d * Box.blocks (A.ρ g) (B.ρ g) =
      Box.blocks (A.ρ g) (B.ρ g) * Box.blocks A.d B.d
    rw [blocks_mul,blocks_mul,A.comm,B.comm]
  square := blocks_square A.square B.square

def first (A : Data G K X) (B : Data G K Y) : Section A (A.sum B) where
  i :=
    { f := fromRows 1 0
      closed := by simp [Data.sum,Box.blocks,fromBlocks_mul_fromRows,fromRows_mul]
      linear g := by simp [Data.sum,Box.blocks,fromBlocks_mul_fromRows,fromRows_mul] }
  r :=
    { f := fromCols 1 0
      closed := by simp [Data.sum,Box.blocks,fromCols_mul_fromBlocks,mul_fromCols]
      linear g := by simp [Data.sum,Box.blocks,fromCols_mul_fromBlocks,mul_fromCols] }
  left := by simp [fromCols_mul_fromRows]

def second (A : Data G K X) (B : Data G K Y) : Section B (A.sum B) where
  i :=
    { f := fromRows 0 1
      closed := by simp [Data.sum,Box.blocks,fromBlocks_mul_fromRows,fromRows_mul]
      linear g := by simp [Data.sum,Box.blocks,fromBlocks_mul_fromRows,fromRows_mul] }
  r :=
    { f := fromCols 0 1
      closed := by simp [Data.sum,Box.blocks,fromCols_mul_fromBlocks,mul_fromCols]
      linear g := by simp [Data.sum,Box.blocks,fromCols_mul_fromBlocks,mul_fromCols] }
  left := by simp [fromCols_mul_fromRows]

end Data

open LocalBasis
variable {P : Subgroup G} [MulAction P X] [MulAction P Y]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
    (a : Based P A.ρ) (b : Based P B.ρ)

open Cancellation

omit [Fact p.Prime] [CharP K p] in
include a b in
theorem based_sum : Based P (A.sum B).ρ := by
  intro g
  change Box.blocks (A.ρ g.val) (B.ρ g.val) = _
  rw [a g,b g]
  ext i j
  cases i <;> cases j <;> simp [Box.blocks,FlagAction.perm]

include a b hp in
theorem at_sum {m : Subgroup P → ℤ} (hA : At P A m) (hB : At P B m) :
    At P (A.sum B) m := by
  obtain ⟨v,hv,sa,ha⟩ := hA
  obtain ⟨w,hw,sb,hb⟩ := hB
  refine ⟨Sum.elim v w,?_,blocks_step sa sb,?_⟩
  · rintro g (i|j)
    · exact hv g i
    · exact hw g j
  intro Q
  have h := together
    (show Step (fun i : fixedPoints Q X => v i.val) (restriction Q A.d)
      from fun i j => sa i.val j.val)
    (restricted_square (hp.to_subgroup Q) (fixed_entries a A.comm) A.square) (ha Q)
    (show Step (fun i : fixedPoints Q Y => w i.val) (restriction Q B.d)
      from fun i j => sb i.val j.val)
    (restricted_square (hp.to_subgroup Q) (fixed_entries b B.comm) B.square) (hb Q)
  exact relabel (pieces Q) (pieces_entries Q A.d B.d) (by rintro (i|i) <;> rfl) h

end Joint

end LieVertices

end
end CommutingLifts
