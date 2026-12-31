module

public import CommutingLifts.LieVerticesHigherNontrivial

/-!
# Adding the two elementary-divisor columns at p = 2
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R B : Type} [CommRing R] [IsDomain R] [Group B] [Fintype B]

namespace Character

theorem dyadic (χ : B →* Rˣ) (s : B) (hn : χ s ≠ 1) (hb : Fintype.card B = 2) :
    q χ s = 2 := by
  have h : (χ s : R)^2 = 1 := by
    rw [← hb,← Units.val_pow_eq_pow_val,← map_pow,pow_card_eq_one,map_one,Units.val_one]
  have he := (sq_eq_one_iff.mp h).resolve_left (fun e => hn (Units.ext e))
  rw [q,he,sub_neg_eq_add,one_add_one_eq_two]

end Character

namespace Series

open PowerSeries

theorem gen_add (f g : ℕ → ℕ) : gen (fun n => f n + g n) = gen f + gen g := by
  apply PowerSeries.ext
  intro n
  rw [map_add,read,read,read,Nat.cast_add]

theorem add_columns (f g : ℕ → ℕ) :
    positive (fun n => f n + g n) = positive f + positive g := by
  unfold positive
  rw [gen_add,mul_add]

variable {H M : Type} [Group H] [AddCommGroup M] [Module R M]
    {ρ : Rep R H M} {p : ℕ} {q : R} {k : ℕ} {U V : PS}

def Law.merged (l : Law ρ p q k U V) (he : q = (p : R)) (n : ℕ) :
    GroupH ρ (n+1) ≃ₗ[R] (Fin (l.f n + l.g n) → Reduction (p : R) R) := by
  subst q
  exact (l.profile.positive n).trans (Powers.plus R _ _ _)

end Series

end
end CommutingLifts.LieVertices.Higher
