module

public import CommutingLifts.LieVerticesYoungDivision

/-!
# The sum over all characteristic-zero roots counts the modular pivot
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical TensorProduct

variable {A B D K : Type} [Field K] {w : A → Multiset D} {α β : Multiset D} {x : A} {N p : ℕ}

theorem rational_contributes [CharZero K] :
    Contributes K w x α ↔ w x = α := by
  constructor
  · rintro ⟨m,hm,he,hp⟩
    rw [(X_charZero x hm).mp hp,one_smul] at he
    exact he
  exact fun h => ⟨1,one_pos,by rw [one_smul,h],(X_charZero x one_pos).mpr rfl⟩

theorem modular_contributes [Fact p.Prime] [CharP K p] :
    Contributes K w x α ↔ ∃ j : ℕ, (p ^ j) • w x = α := by
  constructor
  · rintro ⟨m,hm,he,hp⟩
    obtain ⟨j,rfl⟩ := (X_modular (p := p) x hm).mp hp
    exact ⟨j,he⟩
  rintro ⟨j,hj⟩
  have hp : Nat.Prime p := Fact.out
  exact ⟨_,pow_pos hp.pos _,hj,prim_p_power (prim_X x) j⟩

theorem power_bound [Fact p.Prime] (hβ : 0 < β.card) {j : ℕ}
    (he : (p^j) • β = α) : j < α.card := by
  have hp : Nat.Prime p := Fact.out
  rw [← he,Multiset.card_nsmul]
  exact (Nat.lt_pow_self hp.one_lt).trans_le (Nat.le_mul_of_pos_right _ hβ)

theorem power_unique [Fact p.Prime] (hβ : 0 < β.card) {i j : ℕ}
    (hi : (p^i) • β = α) (hj : (p^j) • β = α) : i = j := by
  have hp : Nat.Prime p := Fact.out
  exact Nat.pow_right_injective hp.two_le (copies_injective hβ (hi.trans hj.symm))

theorem contribution_sum [Fact p.Prime] [CharP K p] (hw : Positive w)
    (hα : α.card ≤ N) (x : A) :
    (if Contributes K w x α then 1 else 0 : ℕ) =
      ∑ j ∈ range (N+1), if Contributes ℚ w x (quotient (p^j) α) then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have ht (j : ℕ) : Contributes ℚ w x (quotient (p^j) α) ↔ (p^j) • w x = α :=
    rational_contributes.trans (quotient_iff (pow_pos hp.pos _) (hw x))
  by_cases h : Contributes K w x α
  · rw [ite_eq_left h]
    obtain ⟨j,hj⟩ := (modular_contributes (p := p)).mp h
    have hj' := power_bound (hw x) hj
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)),ite_eq_left ((ht j).mpr hj)]
    intro i _ hi
    exact ite_eq_right (fun h' => hi (power_unique (hw x) ((ht i).mp h') hj))
  rw [ite_eq_right h]
  symm
  apply sum_eq_zero
  intro i _
  exact ite_eq_right (fun h' => h ((modular_contributes (p := p)).mpr ⟨i,(ht i).mp h'⟩))

end
end CommutingLifts.LieVertices.Young
