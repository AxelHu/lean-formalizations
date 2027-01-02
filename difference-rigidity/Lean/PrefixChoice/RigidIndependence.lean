module
public import PrefixChoice.RigidSchedule

/-!
# Independence of hidden word events from independence of the visible reports
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

open PrefixChoice.Trade.Route

namespace Trial

variable {A S : Type} {m n : ℕ}

variable {I Ω R : Type} [Fintype I] [Fintype Ω]

/-- Given the hidden state, reports have a product distribution.
This condition says that their *unconditional* law is a product as well. -/
def productLaw (p : Ω → ℚ) (w : I → Ω → R → ℚ) :=
  ∀ r : I → R, (∑ x, p x * ∏ i, w i x (r i)) =
    ∏ i, ∑ x, p x * w i x (r i)

theorem integrate_products [Fintype R] (p : Ω → ℚ) (w : I → Ω → R → ℚ)
    (hw : productLaw p w) (f : I → R → ℚ) :
    ∑ x, p x * ∏ i, ∑ r, w i x r * f i r =
      ∏ i, ∑ x, p x * ∑ r, w i x r * f i r := by
  calc
    _ = ∑ r : I → R, (∑ x, p x * ∏ i, w i x (r i)) * ∏ i, f i (r i) := by
      simp_rw [Fintype.prod_sum (κ := fun _ : I => R),prod_mul_distrib,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun r _ => by simp only [sum_mul,mul_assoc]
    _ = ∏ i, ∑ r, (∑ x, p x * w i x r) * f i r := by
      rw [Fintype.prod_sum (κ := fun _ : I => R)]
      exact sum_congr rfl fun r _ => by rw [hw,prod_mul_distrib]
    _ = _ := by
      apply prod_congr rfl
      intro i _
      simp_rw [sum_mul,mul_sum,mul_assoc]
      exact sum_comm

/-- Each factor uses the same face of the same public schedule.
Padding with a scored self-loop lets disjoint requested words be
tested even when every untested coordinate would normally move. -/
theorem independent [Fintype A] (p : Ω → ℚ) (d : I → Schedule A S m n)
    (state : I → Ω → S)
    (h : productLaw p (fun i x => prob (d i) (state i x))) :
    ∑ x, p x * ∏ i, success (d i) (state i x) =
      ∏ i, ∑ x, p x * success (d i) (state i x) := by
  simpa only [read_tape] using
    integrate_products p (fun i x => prob (d i) (state i x)) h (fun i => reward (d i))

end Trial

end PrefixChoice.Rigid
