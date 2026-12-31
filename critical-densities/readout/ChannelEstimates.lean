import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic

/-! ### ReadExpectation -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! An expectation under a finite law. The two copies in spread
are independent draws from that *same* law. -/

variable {α : Type*} [Fintype α]

structure Law (α : Type*) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

namespace Law

variable (q : Law α) (g f : α → ℝ)

def avg (f : α → ℝ) := ∑ i, q.p i * f i

lemma le {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : q.avg f ≤ q.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (q.nonneg i)

lemma const (a : ℝ) : q.avg (fun _ => a) = a := by
  simp only [avg, ← Finset.sum_mul, q.total, one_mul]

lemma scale (a : ℝ) : q.avg (fun i => a * f i) = a * q.avg f := by
  simp only [avg, Finset.mul_sum, mul_left_comm (q.p _) a]

lemma add : q.avg (fun i => f i + g i) = q.avg f + q.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

lemma sub : q.avg (fun i => f i - g i) = q.avg f - q.avg g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

lemma abs : |q.avg f| ≤ q.avg (fun i => |f i|) := by
  simp only [avg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (q.nonneg i)]

lemma square : q.avg f ^ 2 ≤ q.avg (fun i => f i ^ 2) := by
  have hi := q.le (f := fun i => (2 * q.avg f) * f i - (q.avg f)^2)
      (g := fun i => f i ^ 2) (fun i => by nlinarith [sq_nonneg (f i - q.avg f)])
  rw [q.sub, q.scale, q.const] at hi
  linarith

lemma fourth : q.avg f ^ 4 ≤ q.avg (fun i => f i ^ 4) := by
  have hi := pow_le_pow_left₀ (sq_nonneg _) (q.square f) 2
  have hj := q.square (fun i => f i ^ 2)
  simpa only [← pow_mul, show (2:ℕ) * 2 = 4 by decide] using hi.trans hj

def spread (t : α → ℝ) := q.avg fun i => q.avg fun j => (t i - t j) ^ 2

lemma spread_eq (t : α → ℝ) :
    q.spread t = 2 * (q.avg (fun i => t i ^ 2) - q.avg t ^ 2) := by
  have h : ∀ i, q.avg (fun j => (t i - t j) ^ 2) =
      t i ^ 2 - (2 * q.avg t) * t i + q.avg (fun j => t j ^ 2) := by
    intro i
    simp_rw [sub_sq]
    rw [q.add, q.sub, q.const, q.scale]
    ring
  unfold spread
  simp_rw [h]
  rw [q.add, q.sub, q.scale, q.const]
  ring

lemma spread_nonneg (t : α → ℝ) : 0 ≤ q.spread t := by
  rw [q.spread_eq]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (q.square t))

end Law

end CriticalReadout
end

/-! ### ReadStability -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! The observation can be any finite cell. A cancellation estimate
for bounded tests and agreement of two independent posteriors suffice.
There is no lower bound on the individual observation probabilities. -/

lemma cut_compare (x y K : ℝ) (hk : 0 < K) :
    |x ^ 2 - y ^ 2| ≤ 2*K*|x-y| + (1/K^2) * (x ^ 4 + y ^ 4) := by
  have hlow : 0 ≤ 2*K*|x-y| := by positivity
  have hhigh : 0 ≤ (1/K^2) * (x ^ 4 + y ^ 4) := by positivity
  rcases le_total (max (x ^ 2) (y ^ 2)) (K ^ 2) with h | h
  · obtain ⟨hx,hy⟩ := max_le_iff.mp h
    have hl : |x + y| ≤ 2 * K := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x - y)]
    rw [sq_sub_sq, abs_mul]
    exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans (le_add_of_nonneg_right hhigh)
  · have hhi : max (x ^ 2) (y ^ 2) ≤ (1/K^2) * (x ^ 4 + y ^ 4) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hk)]
      refine (mul_le_mul_of_nonneg_left h (le_trans (sq_nonneg x) (le_max_left _ _))).trans ?_
      rcases le_total (x ^ 2) (y ^ 2) with hxy | hxy
      · rw [max_eq_right hxy]
        nlinarith [show 0 ≤ x ^ 4 by positivity]
      · rw [max_eq_left hxy]
        nlinarith [show 0 ≤ y ^ 4 by positivity]
    refine le_trans ?_ (le_add_of_nonneg_left hlow)
    refine le_trans ?_ hhi
    rw [abs_le]
    constructor <;> linarith [sq_nonneg x, sq_nonneg y,
      le_max_left (x ^ 2) (y ^ 2), le_max_right (x ^ 2) (y ^ 2)]

namespace Law

variable {α : Type*} [Fintype α]

/-- Local second-moment comparison before averaging in the observation. -/
theorem local_estimate (q : Law α) (x t : α → ℝ) {K : ℝ} (hk : 0 < K) :
    |q.avg x ^ 2 - q.avg (fun i => t i ^ 2)| ≤
       2*K*|q.avg (fun i => x i - t i)| +
       (1/K^2) * q.avg (fun i => x i ^ 4 + t i ^ 4) + q.spread t / 2 := by
  refine (abs_sub_le _ (q.avg t ^ 2) _).trans ?_
  rw [q.sub, q.add, q.spread_eq, abs_of_nonpos (sub_nonpos.mpr (q.square t))]
  have h := cut_compare (q.avg x) (q.avg t) K hk
  have h4 := mul_le_mul_of_nonneg_left (add_le_add (q.fourth x) (q.fourth t))
    (by positivity : 0 ≤ 1 / K ^ 2)
  linarith

end Law

end CriticalReadout
end

/-! ### ReadCells -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! A comparison based on signed tests of the reading.
The observed score is a posterior mean. Its second moment is
compared to a statistic defined on the *unobserved* address. -/

variable {α β : Type*} [Fintype α] [Fintype β]

structure Channel (α β : Type*) [Fintype α] [Fintype β] where
  out : Law β
  post : β → Law α

namespace Channel

variable (c : Channel α β) (x t : α → ℝ)

def draw (f : α → ℝ) := c.out.avg fun y => (c.post y).avg f

def info (f : α → ℝ) := c.out.avg fun y => ((c.post y).avg f) ^ 2

def twins (f : α → ℝ) := c.out.avg fun y => (c.post y).spread f

def drift (x t : α → ℝ) (e : ℝ) : Prop :=
  ∀ f : β → ℝ, (∀ y, |f y| ≤ 1) →
    c.out.avg (fun y => f y * (c.post y).avg (fun i => x i - t i)) ≤ e

lemma polar {e : ℝ} (h : c.drift x t e) :
    c.out.avg (fun y => |(c.post y).avg (fun i => x i - t i)|) ≤ e := by
  let z := fun y => (c.post y).avg (fun i => x i - t i)
  let f := fun y => if z y < 0 then (-1:ℝ) else 1
  have h1 : ∀ y, |f y| ≤ 1 := by intro y; unfold f; split <;> norm_num
  have h2 : (fun y => |z y|) = fun y => f y * z y := by
    funext y
    unfold f
    split
    · next hneg => rw [abs_of_neg hneg, neg_one_mul]
    · next hn => rw [abs_of_nonneg (le_of_not_gt hn), one_mul]
  change c.out.avg (fun y => |z y|) ≤ e
  rw [h2]
  exact h f h1

theorem estimate {K e : ℝ} (hk : 0 < K) (h : c.drift x t e) :
    |c.info x - c.draw (fun i => t i ^ 2)| ≤
      2*K*e + (1/K^2) * c.draw (fun i => x i ^ 4 + t i ^ 4) + c.twins t / 2 := by
  unfold info draw twins
  rw [← c.out.sub]
  refine (c.out.abs _).trans ?_
  refine (c.out.le (fun y => (c.post y).local_estimate x t hk)).trans ?_
  simp only [div_eq_inv_mul, c.out.add, c.out.scale]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (c.polar x t h)
    (by positivity : 0 ≤ 2*K)) le_rfl) le_rfl

end Channel

end CriticalReadout
end

/-! ### ReadLimits -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! Limit form with varying address spaces and output alphabets. -/

open Filter Topology

variable {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]

namespace Channel

theorem information_limit (c : ∀ n, Channel (A n) (B n)) (x t : ∀ n, A n → ℝ)
    (e : ℕ → ℝ) (C J : ℝ)
    (hc : ∀ n, (c n).drift (x n) (t n) (e n))
    (he : Tendsto e atTop (𝓝 0))
    (h4 : ∀ n, (c n).draw (fun i => x n i ^ 4 + t n i ^ 4) ≤ C)
    (hh : Tendsto (fun n => (c n).twins (t n)) atTop (𝓝 0))
    (hm : Tendsto (fun n => (c n).draw (fun i => t n i ^ 2)) atTop (𝓝 J)) :
    Tendsto (fun n => (c n).info (x n)) atTop (𝓝 J) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine tendsto_order.2 ⟨fun _ hy => Eventually.of_forall fun n => hy.trans_le (abs_nonneg _), ?_⟩
  intro ε hε
  have hv : Tendsto (fun k : ℝ => (1 / k ^ 2) * C) atTop (𝓝 0) := by
    simpa only [one_div, zero_mul] using
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) |>.inv_tendsto_atTop).mul_const C
  obtain ⟨K, hK, hs⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (hv.eventually (gt_mem_nhds hε))).exists
  have hb := (((he.const_mul (2*K)).add_const ((1/K^2) * C)).add
      (hh.div_const 2)).add (hm.sub_const J).abs
  simp only [mul_zero, zero_add, zero_div, add_zero, sub_self, abs_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds hs)] with n hn
  refine lt_of_le_of_lt (abs_sub_le _ ((c n).draw (fun i => t n i ^ 2)) _) ?_
  refine lt_of_le_of_lt (add_le_add ((c n).estimate (x n) (t n) hK (hc n)) le_rfl) ?_
  exact lt_of_le_of_lt (add_le_add
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h4 n) (by positivity))) le_rfl)
    le_rfl) hn

end Channel

end CriticalReadout
end
