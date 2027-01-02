module
public import TriplePrice.LowRow
public import TriplePrice.RootSeparation
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Roots
open Finset

variable {p r i m : ℕ} {t : ℝ}

def jump (p : ℕ) (t : ℝ) : ℕ → ℝ
  | 0 => t
  | i+1 => (p:ℝ)^(i+1)*t - (p:ℝ)^i*t

def levels (hp : p.Prime) (r : ℕ) (ht : 0 ≤ t) : Layers (Fin r) where
  n i := p^i.val
  pos _ := pow_pos hp.pos _
  h i := jump p t i.val
  nonneg i := by
    have h₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
    cases i.val with
    | zero => exact ht
    | succ i =>
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h₁ (Nat.le_succ i)) ht)

theorem jump_sum (p : ℕ) (t : ℝ) (i : ℕ) :
    ∑ j ∈ range (i+1), jump p t j = (p:ℝ)^i*t := by
  rw [sum_range_succ']
  simp only [jump]
  rw [sum_range_sub (fun i => (p:ℝ)^i*t)]
  ring

theorem cap (hp : p.Prime) (ht : 0 ≤ t) (hr : 0 < r) :
    (levels hp r ht).cap = (p:ℝ)^(r-1)*t := by
  change (∑ j : Fin r, jump p t j.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact jump_sum p t s

theorem divisors (hp : p.Prime) (hm : ¬p ∣ m) (j : ℕ) :
    p^j ∣ p^i*m ↔ j ≤ i := by
  refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ h) _⟩
  by_contra! hji
  have hd := dvd_trans (Nat.pow_dvd_pow p (show i+1 ≤ j from hji)) h
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at hd
  exact hm hd

theorem cost (hp : p.Prime) (ht : 0 ≤ t) (hi : i < r) (hm : ¬p ∣ m) :
    (levels hp r ht).cost 0 (p^i*m) = (p:ℝ)^i*t := by
  let f (j : ℕ) := if 0%(p^j) = (p^i*m)%(p^j) then jump p t j else 0
  change (∑ j : Fin r, f j.val) = _
  rw [Fin.sum_univ_eq_sum_range, ← jump_sum p t i]
  have e (j : ℕ) : 0%(p^j) = (p^i*m)%(p^j) ↔ j ∈ range (i+1) := by
    change 0 ≡ p^i*m [MOD p^j] ↔ _
    rw [Nat.modEq_iff_dvd' (Nat.zero_le _), Nat.sub_zero, divisors hp hm, mem_range]
    omega
  simp only [f, e, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (range_mono hi)]

theorem difference (L : Layers (Fin r)) {a b : ℕ} (h : a ≤ b) :
    L.cost a b = L.cost 0 (b-a) := by
  apply sum_congr rfl
  intro j _
  have e : a%L.n j = b%L.n j ↔ 0%L.n j = (b-a)%L.n j := by
    change a ≡ b [MOD L.n j] ↔ 0 ≡ b-a [MOD L.n j]
    rw [Nat.modEq_iff_dvd' h,Nat.modEq_iff_dvd' (Nat.zero_le _), Nat.sub_zero]
  simp only [e]

theorem floor_sum {J : Type*} [Fintype J] (L : Layers J) (n : ℕ) :
    (∑ j ∈ range n, L.cost 0 (j+1)) = L.total n := by
  unfold Layers.cost Layers.total
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have e (j : ℕ) : 0%L.n i = (j+1)%L.n i ↔ L.n i ∣ j+1 := by
    rw [Nat.zero_mod, eq_comm, Nat.dvd_iff_mod_eq_zero]
  simp only [e, ← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]

end TriplePrice.Charged.Roots
