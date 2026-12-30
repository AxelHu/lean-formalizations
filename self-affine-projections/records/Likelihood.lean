import Envelope

noncomputable section
namespace FlagRecovery.Records
open Finset

/-! Finite observation kernels with common nonnegative tails. The prefix
row may be queried on any subset, chosen using either of the two laws. -/
namespace Fibre
open Real
variable {ι Ω : Type*}

def mass (p : ι → ℝ) (A : Finset ι) := ∑ i ∈ A, p i

def atom (s : Finset Ω) (p : Ω → ℝ) (K : Ω → ι → ℝ) (i : ι) :=
  ∑ x ∈ s, p x * K x i

def prodWeight {α : Type*} (d : Finset α) (p : α → Ω → ℝ) (x : Ω) :=
  ∏ i ∈ d, p i x

theorem path_bound {α : Type*} (d : Finset α) {p q : α → Ω → ℝ} {t : ℝ} {x : Ω}
    (hn : ∀ i ∈ d, 0 ≤ p i x)
    (h : ∀ i ∈ d, p i x ≤ exp t * q i x) :
    prodWeight d p x ≤ exp (d.card * t) * prodWeight d q x := by
  have a := prod_le_prod hn h
  rw [prod_mul_distrib, prod_const, ← Real.exp_nat_mul] at a
  exact a

theorem positive_kernel {p q : Ω → ℝ} {K : Ω → ι → ℝ} {s : Finset Ω}
    {C : ℝ} (pos : ∀ x ∈ s, ∀ i, 0 ≤ K x i)
    (h : ∀ x ∈ s, p x ≤ C * q x) (A : Finset ι) :
    mass (atom s p K) A ≤ C * mass (atom s q K) A := by
  unfold atom mass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x hx) (pos x hx i)

def Tail (s : Finset ι) (p q : ι → ℝ) (ε : ℝ) :=
  ∑ i ∈ s, |p i - q i| ≤ ε

theorem event_bound {s A : Finset ι} {p q : ι → ℝ} {ε : ℝ}
    (h : Tail s p q ε) (hA : A ⊆ s) : |mass p A - mass q A| ≤ ε := by
  unfold mass
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum_of_subset_of_nonneg hA (fun i _ _ => abs_nonneg (p i - q i))).trans h

end Fibre
end FlagRecovery.Records
