module
public import CommutingLifts.LieVerticesCountingSylow

/-!
# The wreath recurrence for actual Sylow subgroups in prime-power degree
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin

theorem action_zero (p : ℕ) (G X : Type) [Group G] [MulAction G X] :
    actionCount p 0 G X = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  have hu (u : Coordinates p 0) : u = 1 := Subsingleton.elim _ _
  constructor
  · refine ⟨fun f g => Subtype.ext (MonoidHom.ext ?_)⟩
    intro u
    rw [hu u,map_one,map_one]
  · exact ⟨⟨1,fun u _ _ => hu u⟩⟩

variable {p i b : ℕ} [hp : Fact p.Prime]

theorem action_one (P : Sylow p (Sn (p^0))) {b : ℕ} (hb : 0 < b) :
    actionCount p b P (Letter (p^0)) = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  intro w
  let := letter_nonempty (show 1 ≤ p^0 by simp)
  have hc := Nat.card_le_card_of_injective w.val w.property.injective
  rw [coordinates_card,sylow_size,pow_zero] at hc
  have ht : 1 < p^b := one_lt_pow₀ hp.out.one_lt hb.ne'
  simp at hc
  omega

theorem power_factorization (p i : ℕ) [hp : Fact p.Prime] :
    (p-1) * (p^i).factorial.factorization p = p^i-1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Nat.factorization_factorial_mul hp.out, mul_add, ih, Nat.sub_mul,one_mul]
    have h₁ : p^i ≤ p * p^i := Nat.le_mul_of_pos_left _ hp.out.pos
    have h₂ : 0 < p^i := pow_pos hp.out.pos _
    omega

theorem sylow_power_order (P : Sylow p (Sn (p^i))) :
    Nat.card P = p ^ ((p^i-1)/(p-1)) := by
  rw [sylow_size,← power_factorization p i,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.out.one_lt)]

theorem successor_exponent (p i : ℕ) [hp : Fact p.Prime] :
    (p^(i+1)).factorial.factorization p = 1 + (p^i).factorial.factorization p * p := by
  rw [pow_succ',Nat.factorization_factorial_mul hp.out,mul_comm _ p]
  have h := power_factorization p i
  rw [Nat.sub_mul,one_mul] at h
  have hv : (p^i).factorial.factorization p ≤ p * (p^i).factorial.factorization p :=
    Nat.le_mul_of_pos_left _ hp.out.pos
  have ht : 0 < p^i := pow_pos hp.out.pos _
  omega

theorem sylow_wreath (P : Sylow p (Sn (p^i))) (Q : Sylow p (Sn (p^(i+1)))) (b : ℕ) :
    actionCount p (b+1) Q (Letter (p^(i+1))) =
      actionCount p (b+1) P (Letter (p^i)) ^ p +
      (p^(b+1)-1) * Nat.card P ^ (p-1) * actionCount p b P (Letter (p^i)) := by
  have hx : Nat.card (Cycle p × Letter (p^i)) = p^(i+1) := by
    rw [Nat.card_prod,cycle_card,letter_card,pow_succ']
  have hg : Nat.card (Blocks (Cycle p) P) = p ^ (p^(i+1)).factorial.factorization p := by
    rw [Blocks.order,cycle_card,sylow_size,successor_exponent,pow_add,pow_one,pow_mul]
  let := letter_nonempty (show 1 ≤ p^i from Nat.one_le_pow _ _ hp.out.pos)
  rw [← sylow_transfer hx hg Q (b+1), wreath]

end
end CommutingLifts.LieVertices.Counting
