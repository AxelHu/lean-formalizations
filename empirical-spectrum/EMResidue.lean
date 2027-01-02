import EMLayer

/-! # Collisions among the frequencies off a translated cone -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

variable {b h r a i j Q u v : ℕ}

theorem divisor_level (hb : 1 < b) (hh : 0 < h) :
    ∃ r, b^r ∣ h ∧ ¬ b^(r+1) ∣ h := by
  let s := (range (h+1)).filter fun i => b^i ∣ h
  have hn : s.Nonempty := ⟨0,by simp [s]⟩
  refine ⟨s.max' hn,(mem_filter.mp (max'_mem s hn)).2, ?_⟩
  intro hd
  have hi := Nat.le_of_dvd hh hd
  have hlt := Nat.lt_pow_self hb (n := s.max' hn+1)
  have hm : s.max' hn+1 ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hd⟩
  have := le_max' s _ hm
  omega

theorem different_levels (hb : 0 < b) (hr : b^r ∣ h) (hr' : ¬ b^(r+1) ∣ h)
    (ha : b^a ∣ Q) (hi : i+r < a) (hj : i < j) (hu : Nat.Coprime b u) :
    ¬ h*(b^i*u) ≡ h*(b^j*v) [MOD Q] := by
  intro he
  have hd : b^(i+(r+1)) ∣ Q := dvd_trans (pow_dvd_pow b (by omega)) ha
  have h' : b^(i+(r+1)) ∣ h*(b^j*v) := by
    rw [← mul_assoc, mul_comm h]
    apply dvd_mul_of_dvd_left
    apply dvd_trans (pow_dvd_pow b (show i+(r+1) ≤ j+r by omega))
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ hr
  have hh := (he.dvd_iff hd).mpr h'
  rw [← mul_assoc, mul_comm h] at hh
  have hz := (hu.pow_left _).dvd_of_dvd_mul_right hh
  rw [pow_add] at hz
  exact hr' (Nat.dvd_of_mul_dvd_mul_left (pow_pos hb _) hz)

theorem same_level (hb : 0 < b) (hr : b^r ∣ h) (hr' : ¬ b^(r+1) ∣ h)
    (ha : b^a ∣ Q) (hi : i+r < a) (hu : Nat.Coprime b u) (hv : Nat.Coprime b v)
    (he : h*(b^i*u) ≡ h*(b^j*v) [MOD Q]) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (different_levels hb hr hr' ha hi h hu he)
  · exact h
  · exact False.elim (different_levels hb hr hr' ha (by omega) h hv he.symm)

end Empirical
