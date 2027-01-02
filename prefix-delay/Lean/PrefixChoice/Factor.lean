module
public import PrefixChoice.Halving
public import Mathlib.Data.Nat.Choose.Factorization

/-!
# Reading a missing prime from a factorial power
-/

@[expose] public section
namespace PrefixChoice.Delay

variable {p v s x : ℕ} {D : ℤ}

theorem missing_place (h : ¬ (x.factorial : ℤ)^s ∣ D) :
    ∃ p v : ℕ, ∃ c : ℤ, p.Prime ∧
      (c : ZMod p) ≠ 0 ∧ D = (p : ℤ)^v * c ∧
      v < s * x.factorial.factorization p := by
  have hn : D.natAbs ≠ 0 := by
    intro he
    rw [Int.natAbs_eq_zero.mp he] at h
    exact h (dvd_zero _)
  rw [← Nat.cast_pow,Int.natCast_dvd,
    ← Nat.factorization_le_iff_dvd (pow_ne_zero s x.factorial_ne_zero) hn,
    Nat.factorization_pow,Finsupp.le_def] at h
  push Not at h
  obtain ⟨p,hp⟩ := h
  rw [smul_apply,smul_eq_mul] at hp
  have hpr : p.Prime := by
    by_contra hz
    rw [Nat.factorization_eq_zero_of_not_prime x.factorial hz,mul_zero] at hp
    exact (Nat.not_lt_zero _ hp)
  let v := D.natAbs.factorization p
  have hd : (p : ℤ)^v ∣ D := by
    rw [← Nat.cast_pow,Int.natCast_dvd,hpr.pow_dvd_iff_le_factorization hn]
  obtain ⟨c,hc⟩ := hd
  refine ⟨p,v,c,hpr,?_,hc,hp⟩
  rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro he
  have hz : (p : ℤ)^(v+1) ∣ D := by
    rw [hc,pow_succ]
    exact mul_dvd_mul_left _ he
  rw [← Nat.cast_pow,Int.natCast_dvd] at hz
  exact Nat.pow_succ_factorization_not_dvd hn hpr hz

theorem factorial_times (hp : p.Prime) (hv : v < s * x.factorial.factorization p) :
    ∃ m, 4*p*(s+1+v) ≤ m ∧ lag m v = 56*(s*x)+2 := by
  have ht := hp.two_le
  have hpx : p ≤ x := by
    by_contra! hn
    rw [Nat.factorization_factorial_eq_zero_of_lt hn,mul_zero] at hv
    omega
  have hfa : x.factorial.factorization p * (p-1) ≤ x :=
    (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mp
      (Nat.factorization_factorial_le_div_pred hp x)
  have hl : x.factorial.factorization p ≤ x :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < p-1)).trans hfa
  have hf : p*x.factorial.factorization p ≤ 2*x := by
    rw [Nat.mul_sub, mul_one] at hfa
    rw [mul_comm]
    omega
  have hs := Nat.mul_le_mul_left s hl
  have hb : p * (s+1+v) ≤ 3*(s*x) := by
    calc
      _ = p*s+p*(v+1) := by ring
      _ ≤ x*s+p*(s*x.factorial.factorization p) :=
        Nat.add_le_add (Nat.mul_le_mul_right s hpx) (Nat.mul_le_mul_left p hv)
      _ = x*s+s*(p*x.factorial.factorization p) := by ring
      _ ≤ x*s+s*(2*x) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hf) _
      _ = _ := by ring
  refine ⟨14*(s*x)-2*v,?_,?_⟩
  · rw [Nat.mul_assoc]
    omega
  · unfold lag
    omega

end PrefixChoice.Delay
