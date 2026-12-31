module
public import CommutingLifts.LieVerticesOrbitRankSmall

/-!
# A Brauer class is determined by its fixed basis coordinates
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

variable {P : Subgroup G}
include act scale

theorem extend (z : fixedPoints P X → K) :
    ∃ v : invariantRing P V, ∀ i : fixedPoints P X, b.equivFun v.val i.val = z i := by
  let w (i : X) := if h : i ∈ fixedPoints P X then z ⟨i,h⟩ else 0
  have he (g : P) (i : X) : w (g • i) = w i := by
    by_cases hi : i ∈ fixedPoints P X
    · exact congrArg w (hi g)
    have hn : g • i ∉ fixedPoints P X := by
      intro h
      have hh := h g⁻¹
      rw [inv_smul_smul] at hh
      exact hi (hh.symm ▸ h)
    unfold w
    rw [dite_eq_right hn,dite_eq_right hi]
  have hw : b.equivFun.symm w ∈ invariantRing P V := by
    intro g
    change g.val • b.equivFun.symm w = _
    rw [fixed_iff b act scale _ g.val,b.equivFun.apply_symm_apply]
    exact he g
  refine ⟨⟨_,hw⟩,?_⟩
  intro i
  change b.equivFun (b.equivFun.symm w) i.val = _
  rw [b.equivFun.apply_symm_apply]
  exact dite_eq_left i.property

variable [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem brauer (hp : IsPGroup p P) : Nonempty (Brauer P V ≃ (fixedPoints P X → K)) := by
  choose f hf using fun z : fixedPoints P X → K => extend b act scale z
  have same (u v : invariantRing P V) : br P u = br P v ↔
      ∀ i : fixedPoints P X, b.equivFun u.val i.val = b.equivFun v.val i.val := by
    rw [← sub_eq_zero,← map_sub,vanishing b act scale hp]
    rw [show (u-v).val = u.val - v.val from rfl]
    simp only [map_sub,Pi.sub_apply,sub_eq_zero]
  refine ⟨(Equiv.ofBijective (fun z => br P (f z)) ⟨?_,?_⟩).symm⟩
  · intro z w e
    exact funext (fun i => (hf z i).symm.trans (((same _ _).mp e i).trans (hf w i)))
  · intro x
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨fun i => b.equivFun v.val i.val,(same _ v).mpr (hf _)⟩

end OrbitRank

end LieVertices

end
end CommutingLifts
