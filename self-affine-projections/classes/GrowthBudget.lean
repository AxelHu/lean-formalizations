import GrowthPaths
import ConditionalWeights

noncomputable section
namespace FlagRecovery.Density
open Finset

namespace Cells
open Real

variable {Ω : Type*} {T : Tree Ω} {p q : Ω → ℝ} {X : Ω → ℕ → ℝ}
  {n m L : ℕ} {a : ℝ} {Q : Finset Ω}

namespace Law
variable (h : Law T p q X)
include h

open Growth

theorem initial_value {x : Ω} (hx : x ∈ T.root) :
    X x 0 = (∑ y ∈ T.root, q y)/(∑ y ∈ T.root, p y) := by
  have ht : 0 < ∑ y ∈ T.root, p y := sum_pos h.ambient ⟨x, hx⟩
  rw [h.balance 0 T.root T.initial x hx, mul_div_cancel_left₀ _ ht.ne']

theorem path_price {x : Ω} (hx : x ∈ T.root) (ha : 0 < a) (L : ℕ) :
    q x * (∑ i ∈ range L, payment (X x) a L i) ≤
      q x * (-log ((∑ y ∈ T.root, q y)/(∑ y ∈ T.root, p y))) +
        ∑ i ∈ range L, q x * (X x i / X x (i+1) - 1) := by
  obtain hz|hq := (h.event x hx).eq_or_lt
  · simp [← hz]
  have hp (i : ℕ) (_ : i ≤ L) := h.pos hx hq i
  have hc := charge hp ha
  rw [telescope hp, h.initial_value hx] at hc
  have hh := log_nonpos (h.unit hx L).1 (h.unit hx L).2
  rw [← mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) hq.le

/-- An integrated bound independent of the number of levels and of
the shapes or the number of children in the tree. -/
theorem budget (ha : 0 < a) (L : ℕ) :
    (∑ i ∈ range L, ∑ x ∈ T.root, q x * payment (X x) a L i) ≤
      (∑ x ∈ T.root, q x) * (-log ((∑ y ∈ T.root, q y)/(∑ y ∈ T.root, p y))) := by
  have hs := sum_le_sum (s:=T.root) (fun x hx => h.path_price hx ha L)
  simp only [mul_sum, sum_add_distrib] at hs
  rw [sum_comm (s:=T.root) (t:=range L) (f:=fun x i => q x * payment (X x) a L i),
      sum_comm (s:=T.root) (t:=range L) (f:=fun x i => q x * (X x i / X x (i+1) - 1)),
      ← sum_mul] at hs
  exact hs.trans (add_le_of_nonpos_right (sum_nonpos (fun i _ => h.inverse i)))

end Law
end Cells
end FlagRecovery.Density
