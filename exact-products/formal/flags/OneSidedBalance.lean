import SurpriseBalance

/-! One-sided comparison of identically distributed coarse costs.
An integrable lower bound on their difference has nonpositive mean,
without any integrability assumptions on the costs themselves. -/

noncomputable section
namespace FlagRecovery.Balance
open MeasureTheory Real Set Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V h : Ω → ℝ}

theorem between (n : ℕ) {x y z : ℝ} (hz : z ≤ x-y) :
    |min z (trim n x - trim n y)| ≤ |z| := by
  unfold trim
  simp only [min_def]
  split_ifs <;> rw [abs_le] <;>
    constructor <;> linarith [le_abs_self z,neg_le_abs z,abs_nonneg z]

theorem comparison (mu : Measurable U) (mv : Measurable V)
    (up : ∀ᵐ x ∂P, 0 ≤ U x) (vp : ∀ᵐ x ∂P, 0 ≤ V x)
    (distrib : P.map U = P.map V) (ih : Integrable h P)
    (below : ∀ᵐ x ∂P, h x ≤ U x - V x) :
    (∫ x, h x ∂P) ≤ 0 := by
  let D (n : ℕ) (x : Ω) := trim n (U x) - trim n (V x)
  let H (n : ℕ) (x : Ω) := min (h x) (D n x)
  have idiff (n : ℕ) : Integrable (D n) P := (finite mu up n).sub (finite mv vp n)
  have abr (n : ℕ) : ∀ᵐ x ∂P, ‖H n x‖ ≤ |h x| := by
    filter_upwards [below] with x hx
    rw [Real.norm_eq_abs]
    exact between n hx
  have meas (n : ℕ) : AEStronglyMeasurable (H n) P :=
    (ih.aemeasurable.min (idiff n).aemeasurable).aestronglyMeasurable
  have lim : Tendsto (fun n => ∫ x, H n x ∂P) atTop (𝓝 (∫ x, h x ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _ meas ih.abs abr ?_
    filter_upwards [below] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max (U x) (V x)))] with n hn
    unfold H D trim
    rw [min_eq_left (le_trans (le_max_left _ _) hn),
        min_eq_left (le_trans (le_max_right _ _) hn), min_eq_left hx]
  refine le_of_tendsto lim (Eventually.of_forall fun n => ?_)
  exact (integral_mono (ih.abs.mono' (meas n) (abr n)) (idiff n)
    (fun _ => min_le_right _ _)).trans_eq (trimmed_zero mu mv up vp distrib n)

theorem cancel (mu : Measurable U) (mv : Measurable V)
    (up : ∀ᵐ x ∂P, 0 ≤ U x) (vp : ∀ᵐ x ∂P, 0 ≤ V x)
    (distrib : P.map U = P.map V) (int : Integrable (fun x => U x - V x) P) :
    (∫ x, U x - V x ∂P) = 0 := by
  refine le_antisymm (comparison mu mv up vp distrib int (by simp)) ?_
  have c := comparison mv mu vp up distrib.symm int.neg
    (Eventually.of_forall fun x => by dsimp; linarith)
  simp only [Pi.neg_apply, integral_neg] at c
  exact neg_nonpos.mp c

end FlagRecovery.Balance
