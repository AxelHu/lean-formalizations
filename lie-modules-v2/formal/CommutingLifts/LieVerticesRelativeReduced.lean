module
public import CommutingLifts.LieVerticesRelativeChains
public import CommutingLifts.LieVerticesRelativeSubquotient

/-!
# Top homology of an ordered simplicial complex from its reduced chain complex
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

namespace Simplicial

variable {P A R : Type} [AddCommGroup A] [CommRing R] [Module R A]


variable [PartialOrder P] [Fintype P] {F : List P → Prop}

def cycles (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (F : List P → Prop) (n : ℕ) :=
  chain R A F n ⊓ LinearMap.ker (boundary R A P)

def boundaries (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (F : List P → Prop) (n : ℕ) :=
  (chain R A F (n+1)).map (boundary R A P)

theorem Ordered.boundaries_le (h : Ordered F) (R A : Type) [CommRing R] [AddCommGroup A]
    [Module R A] (n : ℕ) : boundaries R A F n ≤ cycles R A F n := by
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨h.previous hf,h.square hf⟩

abbrev reduced (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (F : List P → Prop) (n : ℕ) :=
  Subquotient (cycles R A F n) (boundaries R A F n)

omit [PartialOrder P] [Fintype P] in
theorem no_higher (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    {n : ℕ} (h : ∀ ⦃a⦄, F a → a.length ≤ n) : chain R A F (n+1) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  change f = 0
  funext a
  by_contra hn
  obtain ⟨ha,hl⟩ := hf hn
  have := h ha
  omega

omit [PartialOrder P] in
theorem boundaries_bot (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    {n : ℕ} (h : ∀ ⦃a⦄, F a → a.length ≤ n) : boundaries R A F n = ⊥ := by
  rw [boundaries,no_higher R A h,Submodule.map_bot]

omit [PartialOrder P] in
theorem top_kernel {S : Submodule R (List P → A)} {n : ℕ}
    (h : ∀ ⦃a⦄, F a → a.length ≤ n) (e : cycles R A F n = S) (f : cycles R A F n) :
    f.val ∈ boundaries R A F n ↔ LinearEquiv.ofEq _ _ e f = 0 := by
  rw [boundaries_bot R A h,Submodule.mem_bot,LinearEquiv.map_eq_zero_iff]
  exact ⟨fun hf => Subtype.ext hf,fun hf => congrArg Subtype.val hf⟩

def topComparison {S : Submodule R (List P → A)} {n : ℕ}
    (h : ∀ ⦃a⦄, F a → a.length ≤ n) (e : cycles R A F n = S) :
    reduced R A F n ≃ₗ[R] S :=
  quotientOnto (cycles R A F n) (boundaries R A F n) (LinearEquiv.ofEq _ _ e).toLinearMap
    (top_kernel h e) (LinearEquiv.ofEq _ _ e).surjective

omit [PartialOrder P] in
theorem topComparison_at {S : Submodule R (List P → A)} {n : ℕ}
    (h : ∀ ⦃a⦄, F a → a.length ≤ n) (e : cycles R A F n = S) (f : cycles R A F n) :
    (topComparison h e (Submodule.Quotient.mk f)).val = f.val := by
  rw [topComparison,quotientOnto_apply]
  subst S
  rfl

end Simplicial

end
end CommutingLifts.LieVertices.Relative
