import FlagWindows.Application

/-! # Preserving a small relative error across upper triangular factors -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Small

variable {d : ℕ} {X Y Z P Q F G U V g K : Frame d} {C H B δ : ℝ}
    {s t r u : Block d}

lemma scaled_upper (hu : Typical.Upper P.val) (s : Block d) :
    Typical.Upper (scale s P).val :=
  fun _ _ h ↦ ChartMove.scale_above hu s h

lemma entry_zero (hp : Typical.Upper P.val) (hq : Typical.Upper Q.val)
    {i j : Fin d} (h : j < i) : (P.val * Q.val) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge k i with hk|hk
  · rw [hp _ _ hk,zero_mul]
  rw [hq _ _ (h.trans_le hk),mul_zero]

/-- The strict lower entries of PZQ are those of P(Z-I)Q. -/
theorem strict (hp : Typical.Upper P.val) (hq : Typical.Upper Q.val)
    (bp : Bound P C) (bq : Bound Q C) (hc : 0 ≤ C)
    (hb : Near Z H) (hh : 0 ≤ H) (hl : CutRecovery.Lower (P * Z * Q)) :
    Near (P * Z * Q) (FlagTiles.factor d C * H) := by
  have h₀ := (ChartMove.small_iff hc).mpr bp
  have h₁ := (ChartMove.small_iff hc).mpr bq
  have h₂ := (ChartMove.near_iff hh).mpr hb
  have ht : ‖P.val * (Z.val - 1) * Q.val‖ ≤ FlagTiles.factor d C * H := by
    refine (ChartMove.triple _ _ _).trans ?_
    exact (show (d:ℝ)^2 * ‖P.val‖ * ‖Z.val-1‖ * ‖Q.val‖ ≤ (d:ℝ)^2 * C * H * C by
      gcongr).trans_eq (by rw [FlagTiles.factor]; ring)
  apply near_of_lower hl (mul_nonneg (factor_nn _ _) hh)
  intro i j hij
  have h := (ChartMove.entry _ i j).trans ht
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.sub_apply,
    entry_zero hp hq hij,sub_zero] at h
  exact h

lemma relative (hs : Shrinks s) (hx : Overlap g X U C) (hy : Overlap g Y V C)
    (hc : 0 ≤ C) (hh : 0 ≤ H) (hb : Near (scale s (X⁻¹ * Y)) H) :
    Near (scale s (U⁻¹ * V)) (FlagTiles.factor d C * H) := by
  have hl := scale_lower s (lower_mul (lower_inv hx.second) hy.second)
  obtain ⟨P,hp,ha⟩ := hx.lift
  obtain ⟨Q,hq,hb'⟩ := hy.lift
  rw [change_scaled s hp hq] at hl ⊢
  exact strict (scaled_upper ha.above _) (scaled_upper hb'.inverse _)
    (upper_bound hs ha.above ha.size) (upper_bound hs hb'.inverse hb'.back) hc hb hh hl

end Small

section Variation

variable {d : ℕ} {X Y Z P Q F G U V g K : Frame d} {C H B δ : ℝ}
    {s t r u : Block d}

def oscillation (d : ℕ) (C δ : ℝ) :=
  (d:ℝ) * (FlagTiles.factor d C * (δ * FlagTiles.diameter d))

lemma transport (hx : Carries K r g X F C) (hy : Carries K r g Y G C)
    (he : mesh u X = mesh u Y)
    (h : Gap u (stack r t) δ) (hs : Shrinks t) (hc : 0 ≤ C) (hd : 0 ≤ δ) :
    Near ((scale t F)⁻¹ * scale t G) (FlagTiles.factor d C * (δ * FlagTiles.diameter d)) := by
  have hh := changes hx.initial hy.initial he h hd
  obtain ⟨U,hu,ha⟩ := hx
  obtain ⟨V,hv,hb⟩ := hy
  rw [scale_relative,← alignment hu hv] at hh
  rw [scale_relative]
  exact relative hs ha.reverse hb.reverse hc (mul_nonneg hd (diameter_nn _)) hh

lemma cancel_cell (he : mesh t F = mesh t G) :
    (part t F)⁻¹ * part t G = (scale t F)⁻¹ * scale t G := by
  unfold FlagTiles.part rest
  unfold FlagTiles.mesh at he
  rw [he]
  simp [mul_assoc]

lemma part_bound (hl : CutRecovery.Lower F) (t : Block d) : Bound (part t F) 1 :=
  FlagTiles.bounded (rest_lower (scale_lower t hl)) (fractional (scale_lower t hl))

/-- There is no term in the bound independent of δ. No regularity
of the transition to a different physical chart is needed. -/
theorem variation (hx : Carries K r g X F C) (hy : Carries K r g Y G C)
    (he : mesh u X = mesh u Y) (hl : mesh t F = mesh t G)
    (h : Gap u (stack r t) δ) (hs : Shrinks t) (hc : 0 ≤ C) (hd : 0 ≤ δ) :
    dist (picture (part t F)) (picture (part t G)) ≤ oscillation d C δ := by
  have hh := transport hx hy he h hs hc hd
  rw [← cancel_cell hl] at hh
  exact (difference (part_bound hx.localChart _) zero_le_one hh
    (mul_nonneg (factor_nn _ _) (mul_nonneg hd (diameter_nn _)))).trans_eq (by
      rw [one_mul,oscillation])

end Variation

end LocalTiles
end
