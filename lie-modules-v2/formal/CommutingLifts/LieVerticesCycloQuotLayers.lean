module

public import CommutingLifts.LieVerticesCycloQuotPrime

/-!
# Counting successive principal-ideal layers by two digits
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycloQuot
noncomputable section

open Module Finset
open scoped Classical

variable {R : Type*} [CommRing R]

abbrev reduce (a : R) : R →+* Principal a := Ideal.Quotient.mk _

def liftDigit {a : R} (x : Principal a) : R :=
  (Ideal.Quotient.mk_surjective x).choose

theorem lift_spec {a : R} (x : Principal a) : reduce a (liftDigit x) = x :=
  (Ideal.Quotient.mk_surjective x).choose_spec

theorem reduce_eq (a x y : R) : reduce a x = reduce a y ↔ a ∣ x-y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem same_digit (a r : R) (x : Principal a) : reduce a (liftDigit x + a * r) = x := by
  have h : reduce a a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
  rw [map_add,lift_spec,map_mul,h,zero_mul,add_zero]

def pair (a b : R) (x : Principal a × Principal b) : Principal (a*b) :=
  reduce (a*b) (liftDigit x.1 + a * liftDigit x.2)

theorem pair_surjective (a b : R) : Function.Surjective (pair a b) := by
  intro y
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective y
  have hd : a ∣ r - liftDigit (reduce a r) := (reduce_eq a _ _).mp (lift_spec _).symm
  obtain ⟨t,ht⟩ := hd
  refine ⟨(reduce a r,reduce b t),?_⟩
  change reduce (a*b) (liftDigit (reduce a r) + a * liftDigit (reduce b t)) = reduce (a*b) r
  symm
  rw [reduce_eq,← sub_sub,ht,← mul_sub]
  exact mul_dvd_mul_left a ((reduce_eq b _ _).mp (lift_spec _).symm)

variable [IsDomain R]

theorem pair_injective {a : R} (ha : a ≠ 0) (b : R) : Function.Injective (pair a b) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  change reduce (a*b) (liftDigit x + a * liftDigit u) =
    reduce (a*b) (liftDigit y + a * liftDigit v) at h
  rw [reduce_eq] at h
  have he := (reduce_eq a _ _).mpr ((dvd_mul_right a b).trans h)
  rw [same_digit,same_digit] at he
  subst y
  rw [add_sub_add_left_eq_sub,← mul_sub,mul_dvd_mul_iff_left ha,← reduce_eq,
    lift_spec,lift_spec] at h
  rw [h]

/-- A bijection of underlying sets. The two factors need not be comaximal. -/
def pairEquiv {a : R} (ha : a ≠ 0) (b : R) :
    Principal a × Principal b ≃ Principal (a*b) :=
  Equiv.ofBijective _ ⟨pair_injective ha b,pair_surjective a b⟩

theorem card_power {a : R} (ha : a ≠ 0) (m : ℕ) :
    Nat.card (Principal (a^m)) = Nat.card (Principal a) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero]
    refine Nat.card_eq_one_iff_unique.mpr ⟨?_,⟨0⟩⟩
    constructor
    intro x y
    rw [← lift_spec x,← lift_spec y,reduce_eq]
    exact one_dvd _
  | succ m ih =>
    rw [pow_succ',← Nat.card_congr (pairEquiv ha _),Nat.card_prod,ih,pow_succ']

end
end CommutingLifts.LieVertices.CycloQuot
