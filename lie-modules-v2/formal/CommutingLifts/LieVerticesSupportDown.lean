module
public import CommutingLifts.LieVerticesOrbitRankSmall
public import CommutingLifts.LieVerticesGreenOrbit
public import CommutingLifts.LieVerticesPermutationEnd

/-!
# Downward Brauer support for any invariant in a permutation algebra.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual MulAction
namespace Support

variable {K G A : Type} [Field K] [Group G] [Fintype G] [Ring A] [Module K A]
    [MulSemiringAction G A] {P Q : Subgroup G} {p : ℕ} [Fact p.Prime] [CharP K p]
    {X : Type} [Fintype X] (b : Basis X K A)
    (perm : ∀ (g : P) i, ∃ j, g • b i = b j)
    (scale : ∀ (g : P) (c : K) (a : A), g • (c • a) = c • (g • a))

omit [Module K A] [Fintype G] [Fact p.Prime] [CharP K p] in
theorem small_in_group {x : A} (h : Q ≤ P) (hs : Small Q x) :
    Small (Q.subgroupOf P) x := by
  let e := Subgroup.subgroupOfEquivOfLe h
  obtain ⟨Y,fY,aY,f,hf,h0,rfl⟩ := hs
  exact ⟨Y,fY,inferInstance,f,fun g => hf (e g),
    fun i hi => h0 i (fun g => hi (e.symm g)),rfl⟩

include perm scale in
theorem downward (hp : IsPGroup p P) (h : Q ≤ P) {x : A}
    (hx : ∀ g : P, g • x = x) (hs : Small Q x) : Small P x := by
  obtain ⟨aX,hb⟩ := OrbitRank.realize b perm
  let y : invariantRing (Q.subgroupOf P) A := ⟨x,fun g => hx g.val⟩
  have hf := (OrbitRank.vanishing b hb scale (hp.to_subgroup (Q.subgroupOf P)) y).mp
    (br_zero.mpr (small_in_group h hs))
  rw [← b.sum_repr x]
  apply ambient_small
  · intro g i
    have he := (OrbitRank.fixed_iff b hb scale x g).mp (hx g) i
    change b.equivFun x (g • i) • b (g • i) = g • (b.equivFun x i • b i)
    rw [he,scale,hb]
  · intro i hi
    have he := hf ⟨i,fun g => hi g.val⟩
    exact (congrArg (fun c : K => c • b i) he).trans (zero_smul K _)

end Support

end LieVertices

end
end CommutingLifts
