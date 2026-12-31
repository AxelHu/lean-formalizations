module

public import CommutingLifts.LieVerticesSplitSymFrobenius
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Traces of permutations in prime characteristic lie in the prime subfield
-/

@[expose] public section

namespace CommutingLifts.LieVertices.SplitSym
noncomputable section

open Module Equiv Equiv.Perm
open scoped Classical

variable {I E V G : Type} [Fintype I] {p : ℕ} [Fact p.Prime]

theorem cycleType_coprime [DecidableEq I] (g : Perm I) {d : ℕ}
    (hd : d.Coprime (orderOf g)) : (g^d).cycleType = g.cycleType := by
  induction g using cycle_induction_on with
  | base_one => rw [one_pow]
  | base_cycles g hg =>
    rw [(hg.pow_iff.mpr hd).cycleType,hg.cycleType,supportFinset_pow_coprime hd]
  | induction_disjoint g h hgh _ ig ih =>
    rw [hgh.orderOf] at hd
    rw [hgh.commute.mul_pow,(hgh.pow_disjoint_pow d d).cycleType_mul,hgh.cycleType_mul,
      ig (hd.of_dvd_right (Nat.dvd_lcm_left _ _)),ih (hd.of_dvd_right (Nat.dvd_lcm_right _ _))]

theorem conjugate_coprime (g : Perm I) {d : ℕ} (hd : d.Coprime (orderOf g)) :
    IsConj (g^d) g := isConj_iff_cycleType_eq.mpr (cycleType_coprime g hd)

theorem order_decrease [Group G] [Finite G] (g : G) (h : p ∣ orderOf g) :
    orderOf (g^p) < orderOf g := by
  have hp : Nat.Prime p := Fact.out
  rw [orderOf_pow,Nat.gcd_eq_right h]
  exact Nat.div_lt_self (orderOf_pos g) hp.one_lt

variable [Field E] [CharP E p] [AddCommGroup V] [Module E V]

theorem trace_conjugate [Group G] (ρ : G →* End E V) {g h : G} (hgh : IsConj g h) :
    LinearMap.trace E V (ρ g) = LinearMap.trace E V (ρ h) := by
  obtain ⟨t,rfl⟩ := isConj_iff.mp hgh
  rw [map_mul ρ,map_mul ρ,LinearMap.trace_mul_comm E (ρ t * ρ g),← mul_assoc,
    ← map_mul ρ,inv_mul_cancel,map_one,one_mul]

theorem trace_fixed [FiniteDimensional E V] (ρ : Perm I →* End E V) (g : Perm I) :
    LinearMap.trace E V (ρ g) ^ p = LinearMap.trace E V (ρ g) := by
  generalize he : orderOf g = k
  induction k using Nat.strong_induction_on generalizing g with
  | ind k ih =>
    have hp : Nat.Prime p := Fact.out
    by_cases h : p ∣ orderOf g
    · have ht := order_decrease g h
      rw [he] at ht
      apply frobenius_inj E p
      rw [frobenius_def,frobenius_def,← trace_pow_p,← map_pow ρ]
      exact ih _ ht (g^p) rfl
    rw [← trace_pow_p,← map_pow ρ]
    exact trace_conjugate ρ (conjugate_coprime g (hp.coprime_iff_not_dvd.mpr h))

theorem fixed_nat {x : E} (h : x ^ p = x) : ∃ n : ℕ, (n : E) = x := by
  have hx := (Subfield.mem_bot_iff_pow_eq_self E p).mpr h
  rw [← ZMod.fieldRange_castHom_eq_bot p,RingHom.mem_fieldRange] at hx
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a.val,by rw [← map_natCast (ZMod.castHom (dvd_refl p) E),ZMod.natCast_zmod_val]⟩

end
end CommutingLifts.LieVertices.SplitSym
