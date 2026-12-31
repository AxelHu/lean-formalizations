module
public import CommutingLifts.LieVerticesGreenCosetTotal

/-!
# Truncation to the normalizer has zero cost in the ambient Brauer quotient.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module MulAction
namespace Green
variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    {M : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]

local notation "I" => indSpace K P S
local notation "J" => inducedRep K P S
local notation "B" => Ambient K G M P S

variable (M) (A : InducedCorner.Data K P H S D T) [Fintype D] [DecidableEq D]
    (h : H ≤ NormGroup P)

variable [Fintype G]
omit [Fintype D] in
theorem fixed_pick (q : G ⧸ P) (hq : q ∈ fixedPoints P (G ⧸ P))
    (c : P ≤ NormGroup P) (f : I) :
    pick K S q (InducedCorner.cut K S c f) = pick K S q f := by
  apply Subtype.ext
  funext g
  rw [pick_apply,pick_apply,InducedCorner.cut_apply]
  by_cases e : (g : G ⧸ P) = q
  · subst q
    have hn : g ∈ NormGroup P :=
      Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer.mp hq
    rw [ite_eq_left hn]
  · rw [ite_eq_right e,ite_eq_right e]

theorem local_support :
    localize P (full M A) = normal P (near M A h) := by
  let u := restrict P (full M A) - down P (near M A h)
  have hu : u.val = east M (A.proj - A.localProj h) :=
    (map_sub (eastMap M) A.proj (A.localProj h)).symm
  have hf : Family P (fun q : G ⧸ P => east M (pick K S q) * u.val) := by
    intro g q
    rw [smul_mul',u.property g]
    exact congrArg (· * u.val) ((family (P := P) M K S).restrict P g q)
  have hu' : Small P u.val := by
    have hh : ∑ q : G ⧸ P, east M (pick K S q) * u.val = u.val := by
      rw [hu,east_total]
    rw [← hh]
    apply small_of_family hf
    intro q hq
    rw [hu,← east_mul]
    have eq : pick K S q * (A.proj - A.localProj h) = 0 := by
      apply LinearMap.ext
      intro f
      rw [mul_apply_eq_comp,LinearMap.sub_apply,map_sub,A.localProj_apply,
        fixed_pick q hq,sub_self]
      rfl
    rw [eq]
    exact map_zero (eastMap M)
  apply Subtype.ext
  exact sub_eq_zero.mp ((map_sub (br P) _ _).symm.trans (br_zero.mpr hu'))

end Green

end LieVertices

end
end CommutingLifts
