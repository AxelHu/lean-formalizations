import FirstCut
import ObservationModuli

/-! A quantitative grid in a chart. Coordinates need only be defined on
the selected part of a cylinder. Neither injectivity nor a measurable
selection of grid points is used. All costs here are in natural units. -/

noncomputable section
open FlagRecovery.Barrier.Passage MeasureTheory Measure Metric Filter Topology Set
open scoped ENNReal
namespace Critical.Selected

theorem smaller_diameters {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∃ H : ℝ, ∀ x ≥ (0:ℝ), ∀ r ≤ ENNReal.ofReal (Real.exp (-x)),
      gauge s c r ≤ ENNReal.ofReal (Real.exp (H - s*x + c * wave x)) := by
  obtain ⟨K,_,step⟩ := wave_increment (div_pos hs hc)
  refine ⟨c*K,fun x hx r hr => ?_⟩
  by_cases zero : r = 0
  · rw [zero,gauge_zero hs]; exact bot_le
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr
  have pos := ENNReal.toReal_pos zero fin
  have nr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at nr
  have neg := Real.log_le_log pos nr
  rw [Real.log_exp] at neg
  let y := -Real.log r.toReal - x
  have hy : 0 ≤ y := by unfold y; linarith
  have cost := mul_le_mul_of_nonneg_left (step x hx y hy) hc.le
  have eq : x+y = -Real.log r.toReal := by unfold y; ring
  rw [eq,mul_add,mul_add,← mul_assoc,mul_div_cancel₀ _ hc.ne'] at cost
  conv_lhs => rw [← ENNReal.ofReal_toReal fin,gauge_real _ _ pos,chargeAt]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith [congrArg (s * ·) eq]

variable {E : Type*} [MetricSpace E] {I : Type} [Fintype I]

def scaledChart (X : Set E) (K L : ℝ) (v : I → ℝ) : Prop :=
  ∃ u : X → I → ℝ, (∀ a i, ‖u a i‖ ≤ K * Real.exp (-v i)) ∧
    ∀ a b t, (∀ i, ‖u a i - u b i‖ ≤ t) → dist a.val b.val ≤ L*t

def excess (v : I → ℝ) (x : ℝ) := ∑ i, max 0 (x - v i)

theorem chart_grid {X : Set E} {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    {v : I → ℝ} (chart : scaledChart X K L v) (x : ℝ) :
    ∃ (J : Type) (_ : Fintype J) (Y : J → Set E), X ⊆ ⋃ j, Y j ∧
    (∀ j, ediam (Y j) ≤ ENNReal.ofReal (Real.exp (-x))) ∧
    (Fintype.card J : ℝ) ≤ (3*(1+2*L*K))^Fintype.card I * Real.exp (excess v x) := by
  classical
  obtain ⟨u,hu,lip⟩ := chart
  let r := Real.exp (-x)/(2*L)
  have pr : 0 < r := by unfold r; positivity
  let R (i : I) := r + K*Real.exp (-v i)
  choose N f _ card near using fun i => grid pr
    (show r ≤ R i from le_add_of_nonneg_right (by positivity))
  let J := (i : I) → Fin (N i)
  let Y (j : J) := Subtype.val '' {a : X | ∀ i, ‖u a i - f i (j i)‖ ≤ r}
  refine ⟨J,inferInstance,Y,?_,?_,?_⟩
  · intro a ha
    let b : X := ⟨a,ha⟩
    choose j hj using fun i => near i (u b i)
      ((hu b i).trans (le_add_of_nonneg_left pr.le))
    exact mem_iUnion.mpr ⟨j,b,hj,rfl⟩
  · intro j
    apply ediam_le_of_forall_dist_le
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    have h (i : I) : ‖u a i - u b i‖ ≤ r+r := by
      rw [← dist_eq_norm]
      apply (dist_triangle _ (f i (j i)) _).trans
      rw [dist_comm (f i (j i)),dist_eq_norm,dist_eq_norm]
      exact add_le_add (ha i) (hb i)
    apply (lip a b _ h).trans
    unfold r
    exact le_of_eq (by field_simp; ring)
  · have single (i : I) : (N i:ℝ) ≤ (3*(1+2*L*K)) * Real.exp (max 0 (x-v i)) := by
      have h := card i
      have p := Real.one_le_exp (le_max_left 0 (x - v i))
      have q := Real.exp_le_exp.mpr (le_max_right 0 (x - v i))
      apply le_of_mul_le_mul_right _ pr
      apply h.trans
      unfold R
      have eq : Real.exp (x-v i)*r*(2*L) = Real.exp (-v i) := by
        unfold r
        rw [mul_assoc, div_mul_cancel₀ _ (by positivity : 2*L ≠ 0),← Real.exp_add]
        ring_nf
      rw [← eq]
      nlinarith only [mul_le_mul_of_nonneg_right p pr.le,
        mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ r*(2*L)*K)]
    unfold J excess
    rw [Fintype.card_pi,Nat.cast_prod,Real.exp_sum]
    simp only [Fintype.card_fin]
    have b := Finset.prod_le_prod (s := Finset.univ) (fun i _ => Nat.cast_nonneg (N i))
      (fun i _ => single i)
    simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,mul_pow] using b

def chartOverhead (I : Type) [Fintype I] (K L H : ℝ) :=
  Real.log ((3*(1+2*L*K))^Fintype.card I) + H

/-- The excess exponent works without any hypothesis on the ordering
of the sides, in particular at a crossing of equal asymptotic rates. -/
theorem chart_price {s c H : ℝ} (bound : ∀ x ≥ (0:ℝ), ∀ r ≤ ENNReal.ofReal (Real.exp (-x)),
      gauge s c r ≤ ENNReal.ofReal (Real.exp (H - s*x + c * wave x)))
    {X : Set E} {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    {v : I → ℝ} (chart : scaledChart X K L v) {x : ℝ} (hx : 0 ≤ x) :
    Cover s c X (ENNReal.ofReal (Real.exp
      (chartOverhead I K L H - (s*x - excess v x) + c * wave x))) := by
  obtain ⟨J,fj,Y,sub,small,card⟩ := chart_grid hK hL chart x
  refine ⟨J,inferInstance,Y,sub,?_⟩
  let a := Real.exp (H - s*x + c * wave x)
  have nn : 0 ≤ a := (Real.exp_pos _).le
  have b := ENNReal.tsum_le_tsum fun j => bound x hx _ (small j)
  apply b.trans
  rw [tsum_fintype,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => nn),Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right card nn).trans (le_of_eq ?_)
  unfold chartOverhead a
  rw [show ∀ t u z : ℝ, (t + u) - (s*x-z) + c * wave x =
      t + z + (u - s*x + c * wave x) from by intros; ring, Real.exp_add (_ + excess v x),Real.exp_add (Real.log _),
    Real.exp_log (by positivity)]

end Critical.Selected
