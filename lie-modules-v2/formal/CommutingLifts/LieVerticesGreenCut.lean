module
public import CommutingLifts.LieVerticesMarksCorner
public import CommutingLifts.LieVerticesRealize
public import CommutingLifts.LieVerticesClassification

/-!
# Restricting a Brauer comparison to a matched pair of corners.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Green

variable {K G M U Z Y : Type} [Field K] [Group G] [Fintype G] {P : Subgroup G}
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]
    [AddCommGroup Z] [Module K Z] [Module (MonoidAlgebra K (Weyl P)) Z]
    [IsScalarTower K (MonoidAlgebra K (Weyl P)) Z]
    [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K (Weyl P)) Y]
    [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]

variable (c : Model K P M Z) (s : Retract (MonoidAlgebra K G) M U)
    (t : Retract (MonoidAlgebra K (Weyl P)) Z Y)
    (h : c.iso (Marks.push P s 1) = t.projector.val)

local notation "i" => Marks.push P s
local notation "j" => corner (K := K) t.i t.r
local notation "k" => corner (K := K) t.r t.i

theorem pushed_move (g : NormGroup P) (x : Brauer P (End K U)) :
    i (normalAct g x) = normalAct g (i x) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply congrArg (br P)
  apply Subtype.ext
  exact corner_equivariant s.i s.r a.val g.val

omit [Fintype G] in
theorem corner_inj : Function.Injective j := by
  have hl : Function.LeftInverse k j := by
    intro x
    apply LinearMap.ext
    intro a
    change t.r (t.i (x (t.r (t.i a)))) = _
    rw [t.left,t.left]
  exact hl.injective

omit [Fintype G] in
theorem corner_mul (x y : End K Y) : j (x*y) = j x * j y := by
  apply LinearMap.ext
  intro z
  change t.i (x (y (t.r z))) = t.i (x (t.r (t.i (y (t.r z)))))
  rw [t.left]

include h in
theorem corner_square (x : Brauer P (End K U)) :
    j (k (c.iso (i x))) = c.iso (i x) := by
  change t.projector.val * c.iso (i x) * t.projector.val = _
  rw [← h,← map_mul,← map_mul,← Marks.push_mul,← Marks.push_mul,one_mul,mul_one]

include h in
theorem corner_back (x : End K Y) :
    i (Marks.pull P s (c.iso.symm (j x))) = c.iso.symm (j x) := by
  apply c.iso.injective
  rw [Marks.push_pull,map_mul,map_mul,h,c.iso.apply_symm_apply]
  change j 1 * j x * j 1 = j x
  rw [← corner_mul,← corner_mul,one_mul,mul_one]

def cornerModel (matchOne : c.iso (i 1) = t.projector.val) : Model K P U Y where
  iso := {
    toFun x := k (c.iso (i x))
    invFun y := Marks.pull P s (c.iso.symm (j y))
    left_inv x := by
      dsimp only
      rw [corner_square c s t matchOne,c.iso.symm_apply_apply,Marks.pull_push]
    right_inv y := by
      dsimp only
      apply corner_inj t
      rw [corner_square c s t matchOne,corner_back c s t matchOne,c.iso.apply_symm_apply]
    map_mul' x y := by
      apply corner_inj t
      rw [corner_mul,corner_square c s t matchOne,corner_square c s t matchOne,corner_square c s t matchOne,
        Marks.push_mul,map_mul]
    map_add' x y := by rw [map_add,map_add,map_add] }
  natural g x := by
    change k (c.iso (i (normalAct g x))) = toWeyl P g • k (c.iso (i x))
    rw [pushed_move,c.natural,corner_equivariant]

theorem realizes_corner (x : Brauer P (End K U)) :
    j ((cornerModel c s t h).iso x) = c.iso (i x) := corner_square c s t h x

end Green

end LieVertices

end
end CommutingLifts
