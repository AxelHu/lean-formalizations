module

public import CommutingLifts.LieVerticesHigherLocalTransfer
public import CommutingLifts.LieVerticesHigherInducedFactors

/-!
# The optional second factor for monomial characters of bounded order
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {B R : Type} [CommGroup B] [Fintype B] [CommRing R] [IsDomain R]

namespace Character

variable (s : B) (m : ℕ)

def hasSecond (R : Type) [CommRing R] (s : B) (m : ℕ) : Prop :=
  Fintype.card B ∣ m ∧ ∃ ζ : B →* Rˣ, ζ s ≠ 1

def extra (R : Type) [CommRing R] (s : B) (m : ℕ) : R :=
  if h : hasSecond R s m then q h.2.choose s else (Fintype.card B : R)

omit [IsDomain R] in
theorem order_prime {U : Type} [Group U] {p : ℕ} (hp : p.Prime)
    (u : U) (hu : u ≠ 1) (h : u ^ p = 1) : orderOf u = p :=
  (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h)).resolve_left
    (fun e => hu (orderOf_eq_one_iff.mp e))

omit [IsDomain R] in
theorem extra_kind (hp : (Fintype.card B).Prime) :
    extra R s m = (Fintype.card B : R) ∨
    (Fintype.card B ∣ m ∧ ∃ u : Rˣ, orderOf u = Fintype.card B ∧ extra R s m = 1 - (u : R)) := by
  by_cases h : hasSecond R s m
  · rw [extra,dite_eq_left h]
    exact Or.inr ⟨h.1,h.2.choose s,order_prime hp _ h.2.choose_spec
      (by rw [← map_pow,pow_card_eq_one,map_one]),rfl⟩
  exact Or.inl (dite_eq_right h)

theorem extra_dvd (hs : Generates s) : extra R s m ∣ (Fintype.card B : R) := by
  rw [extra]
  split
  · rename_i h
    exact divides _ s hs h.2.choose_spec
  exact dvd_refl _

end Character

end
end CommutingLifts.LieVertices.Higher
