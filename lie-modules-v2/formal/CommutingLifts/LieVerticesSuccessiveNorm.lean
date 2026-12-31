module
public import CommutingLifts.LieVerticesFixedFamily

/-!
# Successive vanishing above a subgroup forces a relative norm
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual MulAction
namespace Beyond
variable {G W X A B : Type} [Group G] [Group W] [Ring A] [MulSemiringAction G A]
    [Ring B] [MulSemiringAction W B]

variable {P : Subgroup G} [Fintype G] [Fintype (Weyl P)] (U : Subgroup (Weyl P))
    {C : Type} [Ring C] [MulSemiringAction (Weyl P) C]
    (φ : Brauer P A →+* C)
    (hφ : ∀ (g : NormGroup P) z, φ (normalAct g z) = toWeyl P g • φ z)

attribute [local instance] familyAction

include hφ in
/-- A fixed element in the image is a norm if the Brauer quotients above it
vanish along the specified subgroup. No permutation basis is required. -/
theorem by_stabilizers (empty : ∀ V ≤ U, V ≠ ⊥ → Subsingleton (Brauer (pre V) A))
    (x : invariantRing P A) (hx : ∀ g : pre U, g.val • x.val = x.val) :
    NormImage U (φ (br P x)) := by
  induction U using WellFoundedLT.induction generalizing x with
  | ind U ih =>
    by_cases ht : U = ⊥
    · refine ⟨φ (br P x),?_⟩
      rw [sum_eq_single_of_mem 1 (mem_univ _),Subgroup.coe_one,one_smul]
      intro g _ hg
      exact (hg (Subtype.ext (Subgroup.mem_bot.mp (ht ▸ g.property)))).elim
    let u : invariantRing (pre U) A := ⟨x.val,hx⟩
    have trivial : br (pre U) u = 0 := (empty U le_rfl ht).elim _ _
    obtain ⟨Z,f,a,w,hw,h0,hs⟩ := br_zero.mp trivial
    rw [br_kept U hw x hs,map_sum]
    refine sum_norm U (equivariant U hw φ hφ) ?_ ?_
    · intro i hi
      have he : kept U hw i = 0 := Subtype.ext (h0 i.val (fixed_kept U i hi))
      rw [he,map_zero,map_zero]
    · intro i lt
      exact ih _ lt (fun V h => empty V (h.trans lt.le)) (kept U hw i)
        (stabilized U hw i)

end Beyond

end LieVertices

end
end CommutingLifts
