import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
A rank cost v can be used until normalized time 1/v. Costs are
sorted with multiplicities, including ties. This converts the lower
information integral into the fractional dimension formula.
-/

noncomputable section
namespace FlagRecovery.Greedy
open MeasureTheory Set

def Ordered (l : List ℝ) := l.Pairwise (· ≤ ·) ∧ ∀ x ∈ l, 0 < x

theorem Ordered.head {x : ℝ} {l : List ℝ} (o : Ordered (x::l)) :
    0 < x ∧ (∀ y ∈ l, x ≤ y) ∧ Ordered l :=
  ⟨o.2 _ List.mem_cons_self, (List.pairwise_cons.mp o.1).1,
    (List.pairwise_cons.mp o.1).2, fun y h => o.2 y (List.mem_cons_of_mem x h)⟩

def active : List ℝ → ℝ → ℝ
  | [], _ => 0
  | v :: l, t => (if 0 ≤ t ∧ t*v < 1 then v else 0) + active l t

def value : List ℝ → ℝ → ℝ
  | [], _ => 0
  | v :: l, h => min v h / v + value l (max (h-v) 0)

theorem active_nonneg {l : List ℝ} (o : Ordered l) (t : ℝ) :
    0 ≤ active l t := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    obtain ⟨pos, _, tail⟩ := o.head
    rw [active]
    exact add_nonneg (by split <;> simp [pos.le]) (ih tail)

theorem gone {l : List ℝ} {t : ℝ}
    (off : ∀ v ∈ l, ¬ (0 ≤ t ∧ t*v < 1)) : active l t = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [active, if_neg (off _ List.mem_cons_self), zero_add]
    exact ih fun v h => off _ (List.mem_cons_of_mem x h)

def pulse (v h : ℝ) : ℝ → ℝ :=
  (Ico 0 (1/v)).indicator fun _ => min v h

theorem split {v h : ℝ} {l : List ℝ} (o : Ordered (v::l)) (hp : 0 ≤ h) :
    (fun t => min h (active (v::l) t)) =
      fun t => pulse v h t + min (max (h-v) 0) (active l t) := by
  obtain ⟨pos, first, tail⟩ := o.head
  funext t
  have inside : t ∈ Ico 0 (1/v) ↔ 0 ≤ t ∧ t*v < 1 :=
    and_congr_right' (lt_div_iff₀ pos)
  rw [active, pulse]
  by_cases use : 0 ≤ t ∧ t*v < 1
  · rw [if_pos use, indicator_of_mem (inside.mpr use)]
    have nn := active_nonneg tail t
    rcases le_total h v with low|high
    · rw [min_eq_right low, max_eq_right (sub_nonpos.mpr low), min_eq_left nn,
        add_zero, min_eq_left (by linarith)]
    · rw [min_eq_left high, max_eq_left (sub_nonneg.mpr high)]
      rcases le_total (h-v) (active l t) with enough|short
      · rw [min_eq_left enough, min_eq_left (by linarith)]
        linarith
      · rw [min_eq_right short, min_eq_right (by linarith)]
  · have out : active l t = 0 := by
      apply gone
      rintro y hy ⟨nn,lt⟩
      exact use ⟨nn, (mul_le_mul_of_nonneg_left (first y hy) nn).trans_lt lt⟩
    rw [if_neg use, indicator_of_notMem (mt inside.mp use), out, zero_add,
      min_eq_right hp, min_eq_right (le_max_right _ _), zero_add]

theorem pulse_value {v : ℝ} (pos : 0 < v) (h : ℝ) :
    Integrable (pulse v h) ∧ (∫ t, pulse v h t) = min v h / v := by
  unfold pulse
  constructor
  · apply IntegrableOn.integrable_indicator _ measurableSet_Ico
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)
  · rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico,
      sub_zero, max_eq_left (one_div_nonneg.mpr pos.le), smul_eq_mul, one_div,
      mul_comm, div_eq_mul_inv]

theorem integral_value {l : List ℝ} {h : ℝ} (o : Ordered l) (hp : 0 ≤ h) :
    Integrable (fun t => min h (active l t)) ∧
    (∫ t, min h (active l t)) = value l h := by
  induction l generalizing h with
  | nil =>
    simp only [active, min_eq_right hp, value]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | cons v l ih =>
    obtain ⟨head, _, tail⟩ := o.head
    obtain ⟨ip, ep⟩ := pulse_value head h
    obtain ⟨ia, ea⟩ := ih tail (h := max (h-v) 0) (le_max_right _ _)
    rw [split o hp]
    exact ⟨ip.add ia, by rw [integral_add ip ia, ep, ea, value]⟩

end FlagRecovery.Greedy
