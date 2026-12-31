module
public import CommutingLifts.LieVerticesOrbitRankSum

/-!
# Compatible realizations of a direct sum of representations.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction Cancellation Dade Norms
namespace OrbitRank

variable {G K X Y U V : Type} [Group G] [Field K] [MulAction G X] [MulAction G Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V]
    {ρ : Representation K G U} {σ : Representation K G V}
    {a : Box.System G K X} {b : Box.System G K Y}

def Affords (a : Box.System G K X) (ρ : Representation K G U) : Prop :=
  ∃ e : U ≃ₗ[K] a.H, ∀ (g : G) v, a.rep g (e v) = e (ρ g v)

theorem Affords.direct (ha : Affords a ρ) (hb : Affords b σ) :
    Affords (a.sum b) (ρ.prod σ) := by
  obtain ⟨e,he⟩ := a.direct b
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  refine ⟨(s.prodCongr t).trans e,?_⟩
  rintro g ⟨x,y⟩
  change (a.sum b).rep g (e (s x,t y)) = e (s (ρ g x),t (σ g y))
  rw [he,← hs,← ht]
  rfl

theorem Affords.change {τ : Representation K G V} (h : Affords a ρ)
    (u : V ≃ₗ[K] U) (hu : ∀ g v, ρ g (u v) = u (τ g v)) :
    Affords a τ := by
  obtain ⟨e,he⟩ := h
  refine ⟨u.trans e,fun g v => ?_⟩
  simp only [LinearEquiv.trans_apply,he,hu]

theorem Affords.adjust (ha : Affords a ρ) (n : ℤ) : Affords (a.adjust n) ρ := ha

theorem Affords.models (h : Affords a ρ) :
    (⟨U,ρ⟩ : Space G K).Models a := h

end OrbitRank

end LieVertices

end
end CommutingLifts
