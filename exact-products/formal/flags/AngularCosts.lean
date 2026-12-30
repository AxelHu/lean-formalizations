import WindowTransfer

/-!
A family of fine records spaced L blocks apart. Only the first and
last L discrepancies between whole-grid costs and cumulative scores
matter. In particular no short-block rate is needed for those scores.
-/

noncomputable section
namespace FlagRecovery.Charge.Window
open Finset

def deviation (p : Window) := |p.early.v.price - p.late.v.price|

theorem ends (L k : ℕ) (D : ℕ → ℝ) :
    ∑ i ∈ range k, (D (i+L)-D i) = ∑ i ∈ range L, (D (k+i)-D i) := by
  have e := sum_range_add D k L
  rw [Nat.add_comm k L, sum_range_add] at e
  rw [sum_sub_distrib, sum_sub_distrib]
  simp_rw [Nat.add_comm _ L]
  linarith only [e]

/-- For each start j, H and F are the entire-label surprise and the
cumulative flag score at the chosen angular time. The two inequalities
permit H and F to have completely irregular short increments. -/
structure Accounting (p : ℕ → Window) (L k : ℕ) (B d : ℝ) where
  H : ℕ → ℝ
  F : ℕ → ℝ
  initial : ∀ j < k, (p j).initial.price ≤ H (j+L) - H j + d
  score : ∀ j < k, F (j+L) - F j - d ≤ (p j).late.u.price
  list : ∀ j < k, (p j).early.vAfter.price ≤ d
  start : ∀ j < L, -B ≤ H j - F j
  finish : ∀ j < L, H (k+j) - F (k+j) ≤ B

variable {p : ℕ → Window} {L k : ℕ} {B d h : ℝ}

theorem Accounting.total (a : Accounting p L k B d) (f : ℕ → ℝ) {D₀ : ℝ}
    (step : ∀ i < k, f i ≤ (a.H (i+L) - a.F (i+L)) - (a.H i - a.F i) + D₀) :
    ∑ i ∈ range k, f i ≤ 2*L*B + (k:ℝ)*D₀ := by
  have edge : ∑ i ∈ range L, ((a.H (k+i)-a.F (k+i)) - (a.H i-a.F i))
      ≤ ∑ _i ∈ range L, 2*B := by
    refine sum_le_sum fun i hi => ?_
    have t := mem_range.mp hi
    linarith only [a.finish i t,a.start i t]
  have b := sum_le_sum (s := range k) (fun i hi => step i (mem_range.mp hi))
  rw [sum_add_distrib, ends L k (fun i => a.H i - a.F i)] at b
  simp only [sum_const,card_range,nsmul_eq_mul] at edge b
  linarith only [edge,b]

theorem bill (a : Accounting p L k B d) (e : ∀ j < k, (p j).Estimates h)
    (hp : 0 ≤ h) :
    ∑ j ∈ range k, (p j).deviation ≤ 2*L*B + k*(3*d+3*h) := by
  apply a.total
  intro j t
  unfold deviation
  linarith only [cost (e j t) hp, a.initial j t, a.score j t, a.list j t]

theorem bill_error (a : Accounting p L k B d) (e : ∀ j < k, (p j).Estimates h)
    (hp : 0 ≤ h) :
    ∑ j ∈ range k, (p j).error ≤ 2*L*B + k*(2*d+h) := by
  apply a.total
  intro j t
  linarith only [cap (e j t) hp, a.initial j t, a.score j t]

def loss (p : Window) := p.deviation + p.error

theorem total_loss (a : Accounting p L k B d) (e : ∀ j < k, (p j).Estimates h)
    (hp : 0 ≤ h) :
    ∑ j ∈ range k, (p j).loss ≤ 4*L*B + k*(5*d+4*h) := by
  unfold loss
  rw [sum_add_distrib]
  linarith only [bill a e hp,bill_error a e hp]

end FlagRecovery.Charge.Window
