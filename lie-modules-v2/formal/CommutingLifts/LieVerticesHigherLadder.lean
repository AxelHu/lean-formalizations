module

public import CommutingLifts.LieVerticesHigherNormalize
public import CommutingLifts.LieVerticesHigherTwistBy

/-!
# One ordinary coefficient presentation controls all the twists
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B A : Type} [CommRing R] [CommGroup G] [CommGroup B] [Fintype B]
    [AddCommGroup A] [Module R A]

def Covariant (ρ : Rep R G A) : Prop :=
  ∀ φ : G ≃* G, ∃ e : A ≃ₗ[R] A, Equivariant ρ (Model.pull φ ρ) e.toLinearMap

/-- Starting at the unweighted line, this stores one *untwisted* presentation
per rank, with equivariance under linear changes of coordinates. The index a
counts extensions after the initial line, so the actual rank is a+1. -/
inductive Ladder (R B : Type) [CommRing R] [CommGroup B] [Fintype B] :
    ∀ {G A : Type} [CommGroup G] [AddCommGroup A] [Module R A],
      Rep R G A → ℕ → Type 1
  | line : Ladder R B (Character.source (1 : B →* Rˣ)) 0
  | change {H M J N : Type} [CommGroup H] [CommGroup J] [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] {ρ : Rep R H M} {σ : Rep R J N} {a : ℕ}
      (t : Ladder R B ρ a) (e : Relabel ρ σ) : Ladder R B σ a
  | extend {H M I L : Type} [CommGroup H] [AddCommGroup M] [Module R M]
      [Fintype I] [AddCommGroup L] [Module R L] {ρ : Rep R H M}
      {u : Option I → H →* B} {κ : Rep R (H × B) L} {a : ℕ}
      (t : Ladder R B ρ a) (e : Line.Sequence u ρ κ)
      (hi : Fintype.card I + 1 = Fintype.card B^(a+1))
      (hc : Covariant κ) : Ladder R B κ (a+1)

namespace Ladder

variable {a : ℕ} {ρ : Rep R G A} (d : Ladder R B ρ a)

include d in
theorem finite : Finite G := by
  induction d with
  | line => exact inferInstance
  | change t e h => exact Finite.of_equiv _ e.φ.toEquiv
  | extend t e hi hc h => exact inferInstance

include d in
theorem exponent : ∀ x : G, x ^ Fintype.card B = 1 := by
  induction d with
  | line => exact fun _ => pow_card_eq_one
  | change t e h =>
    intro y
    obtain ⟨x,rfl⟩ := e.φ.surjective y
    rw [← map_pow,h,map_one]
  | extend t e hi hc h =>
    rintro ⟨x,y⟩
    rw [Prod.pow_mk,h,pow_card_eq_one]
    rfl

include d in
theorem hasLine : ∃ (j : B →* G) (f : G →* B), ∀ b, f (j b) = b := by
  induction d with
  | line => exact ⟨.id _,.id _,fun _ => rfl⟩
  | change t e h =>
    obtain ⟨j,f,hj⟩ := h
    refine ⟨e.φ.toMonoidHom.comp j,f.comp e.φ.symm.toMonoidHom,fun b => ?_⟩
    exact (congrArg f (e.φ.symm_apply_apply _)).trans (hj b)
  | extend t e hi hc h => exact ⟨.inr _ _,.snd _ _,fun _ => rfl⟩

end Ladder

end
end CommutingLifts.LieVertices.Higher
