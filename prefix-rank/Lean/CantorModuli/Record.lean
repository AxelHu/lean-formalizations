module
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.Ring

/-!
# Sparse signatures of rounded trajectories

A nonzero discrepancy is stored after multiplying by the scale of its
position relative to the start of the window. Zeros transmit no scale.
This is why we need only a bound on the range of clock increments
over windows of a *fixed length*. No bound on the total number of clock
words is required.
-/

@[expose] public section
namespace CantorModuli

structure Clock where
  q : ℕ
  b : ℕ
  hq : 0 < q
  hb : 0 < b
  time : ℕ → ℕ
  monotone : Monotone time

namespace Clock

variable (d : Clock)

def jump (i h : ℕ) := d.time (i+h) - d.time i

def factor (i h : ℕ) := d.b ^ d.jump i h

def err (r : ℕ → ℕ) (i : ℕ) : ℤ :=
  ↑(d.factor i 1) * r (i+1) - (d.q:ℤ) * r i

def token (r : ℕ → ℕ) (i t : ℕ) : ℤ :=
  (d.factor i t:ℤ) * d.err r (i+t)

@[simp] theorem factor_zero (i : ℕ) : d.factor i 0 = 1 := by simp [factor,jump]

theorem factor_pos (i h : ℕ) : 0 < d.factor i h := Nat.pow_pos d.hb

theorem factor_add (i h k : ℕ) :
    d.factor i (h+k) = d.factor i h * d.factor (i+h) k := by
  unfold factor jump
  rw [← pow_add,← Nat.add_assoc]
  have h₁ := d.monotone (Nat.le_add_right i h)
  have h₂ := d.monotone (Nat.le_add_right (i+h) k)
  congr 1
  omega

theorem factor_step (i t : ℕ) :
    d.factor i (t+1) = d.factor i t * d.factor (i+t) 1 := d.factor_add i t 1

variable (r : ℕ → ℕ)

theorem token_zero (i t : ℕ) : d.token r i t = 0 ↔ d.err r (i+t) = 0 := by
  simp [token,(d.factor_pos i t).ne']

theorem transport (i t : ℕ) :
    (d.factor i (t+1):ℤ) * r (i+(t+1)) =
      d.q * ((d.factor i t:ℤ) * r (i+t)) + d.token r i t := by
  rw [d.factor_step,← Nat.add_assoc]
  unfold token err
  rw [Nat.cast_mul]
  ring

theorem cancel (i j h : ℕ)
    (hrec : ∀ t < h, d.token r i t = d.token r j t) :
    d.factor i h * r (i+h) + d.q^h * r j =
      d.factor j h * r (j+h) + d.q^h * r i := by
  suffices e : (d.factor i h:ℤ) * r (i+h) - d.factor j h * (r (j+h):ℤ) =
        (d.q:ℤ)^h * r i - (d.q:ℤ)^h * r j by
    have he : (d.factor i h:ℤ) * r (i+h) + (d.q:ℤ)^h * r j =
      d.factor j h * (r (j+h):ℤ) + (d.q:ℤ)^h * r i := by omega
    exact_mod_cast he
  induction h with
  | zero => simp
  | succ t ih =>
    rw [d.transport r i t, d.transport r j t, hrec t t.lt_succ_self,
      add_sub_add_right_eq_sub,← mul_sub,ih (fun a ha => hrec a (by omega))]
    ring

def modulus (k h : ℕ) := d.b^k / Nat.gcd (d.b^k) (d.q^h)

theorem unscale {k h a : ℕ} (hd : d.b^k ∣ d.q^h * a) :
    d.modulus k h ∣ a := by
  have hp := Nat.gcd_pos_of_pos_left (d.q^h) (Nat.pow_pos (n := k) d.hb)
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    ← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact hd

theorem window_sub {i j h k : ℕ}
    (hi : k ≤ d.jump i h) (hj : k ≤ d.jump j h)
    (hrec : ∀ t < h, d.token r i t = d.token r j t) :
    d.modulus k h ∣ (r i - r j) := by
  have hd₁ : d.b^k ∣ d.factor i h * r (i+h) :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  have hd₂ : d.b^k ∣ d.factor j h * r (j+h) :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _
  have he := d.cancel r i j h hrec
  apply d.unscale
  rw [Nat.mul_sub]
  have eq : d.q^h * r i - d.q^h * r j =
      d.factor i h * r (i+h) - d.factor j h * r (j+h) := by omega
  rw [eq]
  exact Nat.dvd_sub hd₁ hd₂

/-- Sparse signatures distinguish all starting states below the reduced
denominator of the window's least possible final multiplier. -/
theorem unique_state {i j h k : ℕ}
    (hi : k ≤ d.jump i h) (hj : k ≤ d.jump j h)
    (si : r i < d.modulus k h) (sj : r j < d.modulus k h)
    (hrec : ∀ t < h, d.token r i t = d.token r j t) : r i = r j := by
  have a := d.window_sub r hi hj hrec
  have b := d.window_sub r hj hi (fun t ht => (hrec t ht).symm)
  rcases lt_trichotomy (r i) (r j) with lt | eq | gt
  · have := Nat.le_of_dvd (by omega) b
    omega
  · exact eq
  · have := Nat.le_of_dvd (by omega) a
    omega

end Clock
end CantorModuli
