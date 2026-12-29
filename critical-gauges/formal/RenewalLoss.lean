import RenewalReports

/-! Lower bounds for the information lost by identifying two outcomes.
The two events need not exhaust the fibre they share. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace Renewal

/-- Binary entropy in bits. -/
def binary (p : ℝ) : ℝ := p * bits p + (1-p) * bits (1-p)

/-- The loss from identifying a pair of masses. -/
def charge (a b : ℝ) : ℝ := (a+b) * binary (a / (a+b))

theorem charge_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    charge a b = a * (bits a - bits (a+b)) + b * (bits b - bits (a+b)) := by
  have pos := add_pos ha hb
  rw [charge, binary, show 1 - a / (a+b) = b / (a+b) by field_simp; ring]
  unfold bits
  rw [Real.log_div ha.ne' pos.ne', Real.log_div hb.ne' pos.ne']
  field_simp
  ring

theorem charge_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < charge a b := by
  rw [charge_eq ha hb]
  have down {x y : ℝ} (pos : 0 < x) (lt : x < y) : bits y < bits x :=
    div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log pos lt)) log_two_pos
  exact add_pos (mul_pos ha (sub_pos.mpr (down ha (lt_add_of_pos_right a hb))))
    (mul_pos hb (sub_pos.mpr (down hb (lt_add_of_pos_left b ha))))

theorem charge_scale {a b r : ℝ} (hr : 0 < r) :
    charge (r*a) (r*b) = r * charge a b := by
  rw [charge,charge,← mul_add,mul_div_mul_left _ _ hr.ne',mul_assoc]

theorem charge_le {a b u v m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (hm : u + v ≤ m) :
    charge a b ≤ a * (bits u - bits m) + b * (bits v - bits m) := by
  have pos := (add_pos hu hv).trans_le hm
  have l := gibbs_atom ha.le (le_add_of_nonneg_right hb.le) (div_pos hu pos).le
    (fun _ => div_pos hu pos)
  have r := gibbs_atom hb.le (le_add_of_nonneg_left ha.le) (div_pos hv pos).le
    (fun _ => div_pos hv pos)
  have diff {x : ℝ} (h : 0 < x) : bits (x/m) = bits x - bits m := by
    unfold bits
    rw [Real.log_div h.ne' pos.ne']
    ring
  rw [diff hu] at l
  rw [diff hv] at r
  have e : (a+b)*(u/m)+(a+b)*(v/m) ≤ a+b := by
    rw [←mul_add,←add_div]
    exact mul_le_of_le_one_right (add_pos ha hb).le ((div_le_one pos).mpr hm)
  have bound := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) log_two_pos.le
  rw [charge_eq ha hb]
  refine (add_le_add l r).trans ?_
  rw [add_add_add_comm, ← add_div, sub_add_sub_comm]
  exact add_le_of_nonpos_right bound

namespace Report

variable {Ω Δ I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
    {μ : Measure Ω} {ν : Measure Δ} {X : Report Ω I} {Y : Report Ω J}

theorem mass_pull {u : Δ → Ω} (h : MeasurePreserving u ν μ) (X : Report Ω I)
    (i : I) : mass ν (X.pull h.measurable) i = mass μ X i := by
  unfold mass Measure.real
  change (ν (u ⁻¹' X.fibre i)).toReal = _
  rw [← Measure.map_apply h.measurable (X.fibre_m i), h.map_eq]

variable [Countable I]

theorem pull_cost {u : Δ → Ω} (h : MeasurePreserving u ν μ)
    (x : FiniteCost μ X) :
    FiniteCost ν (X.pull h.measurable) ∧ H ν (X.pull h.measurable) = H μ X := by
  have eq : info ν (X.pull h.measurable) = (info μ X) ∘ u := by
    funext y
    rw [info, mass_pull h]
    rfl
  rw [FiniteCost, H, eq]
  refine ⟨h.integrable_comp_of_integrable x, ?_⟩
  have e := integral_map_of_stronglyMeasurable (μ := ν)
    h.measurable (info_m μ X).stronglyMeasurable
  rw [h.map_eq] at e
  exact e.symm

variable [Countable J] [IsProbabilityMeasure μ]

theorem equivalent_cost (h : FiniteCost μ X)
    (eq : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, X y = X x ↔ Y y = Y x) :
    FiniteCost μ Y ∧ H μ Y = H μ X := by
  have a : FiniteCost μ Y ∧ H μ Y ≤ H μ X :=
    finer h (eq.mono fun _ u => u.mono fun _ v => v.mp)
  have b : FiniteCost μ X ∧ H μ X ≤ H μ Y :=
    finer a.1 (eq.mono fun _ u => u.mono fun _ v => v.mpr)
  exact ⟨a.1,le_antisymm a.2 b.2⟩

theorem post_cost (h : FiniteCost μ X) (g : I → J) :
    FiniteCost μ (X.post g) ∧ H μ (X.post g) ≤ H μ X :=
  finer h (ae_of_all _ fun _ => ae_of_all _ fun _ e => congrArg g e)

end Report
end Renewal
end
