module
public import CommutingLifts.LieVerticesOrbitRankAction

/-!
# Proper traces are exactly the invariant vectors vanishing on the fixed basis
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
variable [MulAction G X]
    (act : ∀ g : G, ∀ x, g • b x = b (g • x))
    (scale : ∀ (g : G) (c : K) (v : V), g • (c • v) = c • (g • v))

include act scale

theorem orbits :
    Nonempty (invariantRing G V ≃ (Packet.Orb G X → K)) := by
  refine ⟨{
    toFun := fun u => Packet.sample G X (b.equivFun u.val)
    invFun := fun v => ⟨b.equivFun.symm (Packet.pull G v),?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro g
    rw [fixed_iff b act scale,b.equivFun.apply_symm_apply]
    exact fun i => congrArg v (Packet.unchanged g i)
  · intro v
    apply Subtype.ext
    change b.equivFun.symm (Packet.pull G (Packet.sample G X (b.equivFun v.val))) = v.val
    rw [Packet.pull_all,LinearEquiv.symm_apply_apply]
    intro g
    funext i
    exact (fixed_iff b act scale v.val g⁻¹).mp (v.property _) i
  · intro v
    simp only [LinearEquiv.apply_symm_apply,Packet.sample_pull]

variable [Fintype G] {P : Subgroup G} {p : ℕ} [Fact p.Prime] [CharP K p]

theorem vanishing (hp : IsPGroup p P) (u : invariantRing P V) :
    br P u = 0 ↔ ∀ i : fixedPoints P X, b.equivFun u.val i.val = 0 := by
  rw [br_zero]
  constructor
  · rintro ⟨Y,fi,ac,f,hf,hz,hs⟩ i
    rw [← hs,map_sum,Finset.sum_apply]
    refine (Moving.sum_fixed hp (fun y => b.equivFun (f y) i.val) ?_).trans ?_
    · intro g y
      rw [hf]
      exact (congrArg (b.equivFun (g • f y)) (i.property g).symm).trans
        (coefficients b act scale g.val _ i.val)
    · exact sum_eq_zero (fun j _ => by rw [hz j.val j.property,map_zero]; rfl)
  · intro h
    refine ⟨X,inferInstance,inferInstance,fun i => b.equivFun u.val i • b i,?_,?_,b.sum_repr _⟩
    · intro g i
      have he := (fixed_iff b act scale u.val g.val).mp (u.property g) i
      change b.equivFun u.val (g.val • i) • b (g.val • i) = g.val • _
      rw [he,scale,act]
    · intro i hi
      exact (congrArg (fun c : K => c • b i) (h ⟨i,hi⟩)).trans (zero_smul K _)

end OrbitRank

end LieVertices

end
end CommutingLifts
