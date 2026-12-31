module
public import CommutingLifts.LieVerticesDetectionLocal

/-!
# Simultaneous split detection for rectangular permutation matrices.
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

omit [Fact p.Prime] [CharP K p] [Fintype G] in
theorem upper_right (s : invariantRing P Z) : Intertwines P s.val.toBlocks₁₂ := by
  intro g i j
  have hv : g.val • s.val = s.val := s.property g
  have he := entries g.val s.val (Sum.inl i) (Sum.inr j)
  rw [hv] at he
  exact he

include hp h in
theorem injective (hi : ∀ Q ≤ P, Function.Injective (part Q f).mulVecLin) :
    ∃ w : Matrix X Y K, Intertwines P w ∧ w * f = 1 := by
  have hs : IsIdempotentElem (source X Y K) := by
    change source X Y K * source X Y K = _
    simp [source,fromBlocks_multiply]
  have hf : arrow f * source X Y K = arrow f := by simp [arrow,source,fromBlocks_multiply]
  obtain ⟨s,hs⟩ := left (arrow f) (source X Y K) (arrow_invariant h) source_invariant hs hf
    (fun Q le => left_cut (hp.to_le le) (fun g => h ⟨g,le g.property⟩) (hi Q le))
  refine ⟨s.val.toBlocks₁₂,upper_right s,?_⟩
  rw [← fromBlocks_toBlocks s.val,arrow,fromBlocks_multiply] at hs
  have hh := congrArg toBlocks₁₁ hs
  simpa [source] using hh

include hp h in
theorem surjective (hi : ∀ Q ≤ P, Function.Surjective (part Q f).mulVecLin) :
    ∃ w : Matrix X Y K, Intertwines P w ∧ f * w = 1 := by
  have hs : IsIdempotentElem (target X Y K) := by
    change target X Y K * target X Y K = _
    simp [target,fromBlocks_multiply]
  have hf : target X Y K * arrow f = arrow f := by simp [arrow,target,fromBlocks_multiply]
  obtain ⟨s,hs⟩ := right (arrow f) (target X Y K) (arrow_invariant h) target_invariant hs hf
    (fun Q le => right_cut (hp.to_le le) (fun g => h ⟨g,le g.property⟩) (hi Q le))
  refine ⟨s.val.toBlocks₁₂,upper_right s,?_⟩
  rw [← fromBlocks_toBlocks s.val,arrow,fromBlocks_multiply] at hs
  have hh := congrArg toBlocks₂₂ hs
  simpa [target] using hh

end Detection

end LieVertices

end
end CommutingLifts
