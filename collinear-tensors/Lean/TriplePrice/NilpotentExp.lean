module
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

/-!
# Truncated exponential along one nilpotent direction

No assertion about the exponential of an arbitrary sum is used.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Residue
open Finset
variable {R : Type*} [CommRing R] {p : ℕ}


theorem triangle (f : ℕ → ℕ → R) (hf : ∀ i j, p ≤ i+j → f i j = 0) :
    (∑ i ∈ range p, ∑ j ∈ range p, f i j) =
      ∑ n ∈ range p, ∑ i ∈ range (n+1), f i (n-i) := by
  let t := (range p ×ˢ range p).filter fun z => z.1+z.2 < p
  have he : (∑ z ∈ t, f z.1 z.2) = ∑ i ∈ range p, ∑ j ∈ range p, f i j := by
    rw [← sum_product' (range p) (range p) f]
    apply sum_filter_of_ne
    exact fun z _ h => lt_of_not_ge fun h' => h (hf _ _ h')
  rw [← he, sum_sigma']
  symm
  apply sum_bij (fun z _ => (z.2,z.1-z.2))
  · rintro ⟨n,i⟩ hz
    simp only [mem_sigma,mem_range] at hz
    simp only [t,mem_filter,mem_product,mem_range]
    omega
  · rintro ⟨n,i⟩ hz ⟨m,j⟩ hw h
    simp only [mem_sigma,mem_range] at hz hw
    simp only [Prod.mk.injEq] at h
    obtain rfl : i=j := h.1
    obtain rfl : n=m := by omega
    rfl
  · rintro ⟨i,j⟩ ht
    simp only [t,mem_filter,mem_product,mem_range] at ht
    refine ⟨⟨i+j,i⟩,?_,?_⟩
    · simp only [mem_sigma,mem_range];omega
    · simp
  · exact fun _ _ => rfl

def coefficient (R : Type*) [CommRing R] (n : ℕ) : R := Ring.inverse (n.factorial : R)
def E (p : ℕ) (x : R) := ∑ n ∈ range p, x^n * coefficient R n

variable [Fact p.Prime] [CharP R p]

theorem small {n : ℕ} (hn : n < p) : IsUnit (n.factorial : R) := by
  have hp := Fact.out (p := p.Prime)
  rw [CharP.isUnit_natCast_iff hp,hp.dvd_factorial]
  exact not_le.mpr hn

theorem coefficient_split {n i : ℕ} (hn : n < p) (hi : i ≤ n) :
    coefficient R i * coefficient R (n-i) = (n.choose i : R) * coefficient R n := by
  have hu : IsUnit (n.factorial : R) := small hn
  have hl : IsUnit (i.factorial : R) := small (hi.trans_lt hn)
  have hr : IsUnit ((n-i).factorial : R) := small (by omega : n-i < p)
  apply hu.mul_right_cancel
  unfold coefficient
  rw [mul_assoc (n.choose i : R),Ring.inverse_mul_cancel _ hu,mul_one]
  have he : (n.factorial : R) = (n.choose i : R) * i.factorial * (n-i).factorial := by
    rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hi]
  rw [he]
  calc
    _ = (n.choose i : R)*(Ring.inverse (i.factorial : R)*i.factorial)*
        (Ring.inverse ((n-i).factorial : R)*(n-i).factorial) := by ring
    _ = _ := by rw [Ring.inverse_mul_cancel _ hl,Ring.inverse_mul_cancel _ hr,mul_one,mul_one]

theorem combine {L : R} (hL : L^p=0) (x y : R) :
    E p (L*x) * E p (L*y) = E p (L*(x+y)) := by
  unfold E
  rw [sum_mul_sum, triangle (p := p)]
  · apply sum_congr rfl
    intro n hn
    rw [mul_add,add_pow,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hn hi
    rw [mul_mul_mul_comm,coefficient_split hn (by omega : i ≤ n)]
    ring
  intro i j h
  rw [mul_pow,mul_pow]
  have h₁ := pow_eq_zero_of_le h hL
  rw [pow_add] at h₁
  calc
    _ = (L^i*L^j) * (x^i * coefficient R i * (y^j * coefficient R j)) := by ring
    _ = 0 := by rw [h₁,zero_mul]

end TriplePrice.Residue
