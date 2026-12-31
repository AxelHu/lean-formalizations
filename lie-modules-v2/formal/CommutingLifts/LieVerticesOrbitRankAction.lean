module
public import CommutingLifts.LieVerticesPermutationEnd
public import CommutingLifts.LieVerticesMoving

/-!
# Counting invariants and Brauer coordinates for a permuted basis
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction
namespace OrbitRank

variable {G X V K : Type} [Group G] [Ring V] [Field K] [Module K V] [MulSemiringAction G V]
    [Fintype X] (b : Basis X K V)
omit [Fintype X] in
theorem realize (h : ∀ g : G, ∀ x, ∃ y, g • b x = b y) :
    ∃ _ : MulAction G X, ∀ g : G, ∀ x, g • b x = b (g • x) := by
  choose u hu using h
  let a : MulAction G X := {
    smul := u
    one_smul := fun x => b.injective ((hu 1 x).symm.trans (one_smul G _))
    mul_smul := fun g j x => b.injective (by
      change b (u (g*j) x) = b (u g (u j x))
      rw [← hu,← hu,← hu,mul_smul]) }
  exact ⟨a,hu⟩

variable [MulAction G X]
    (act : ∀ g : G, ∀ x, g • b x = b (g • x))
    (scale : ∀ (g : G) (c : K) (v : V), g • (c • v) = c • (g • v))

include act scale in
theorem coefficients (g : G) (v : V) (x : X) :
    b.equivFun (g • v) (g • x) = b.equivFun v x := by
  have he : g • v = ∑ i, b.equivFun v (g⁻¹ • i) • b i := by
    calc
      _ = g • (∑ i, b.equivFun v i • b i) := by rw [show ∑ i, b.equivFun v i • b i = v from b.sum_repr v]
      _ = _ := by
        rw [Finset.smul_sum]
        apply Fintype.sum_equiv (toPerm g)
        intro i
        change _ = b.equivFun v (g⁻¹ • g • i) • b (g • i)
        rw [scale,act,inv_smul_smul]
  rw [he,map_sum,Finset.sum_apply]
  simp [Basis.equivFun_apply,Finsupp.single_apply,mul_ite]

include act scale in
theorem fixed_iff (v : V) (g : G) :
    g • v = v ↔ ∀ i, b.equivFun v (g • i) = b.equivFun v i := by
  constructor
  · intro h i
    simpa only [h] using coefficients b act scale g v i
  · intro h
    apply b.equivFun.injective
    funext i
    obtain ⟨i,rfl⟩ := (toPerm g : Equiv.Perm X).surjective i
    exact (coefficients b act scale g v i).trans (h i).symm

end OrbitRank

end LieVertices

end
end CommutingLifts
