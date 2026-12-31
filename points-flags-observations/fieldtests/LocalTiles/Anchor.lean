import LocalTiles.Coordinates

/-! # Cancellation of the same anchor at two samples -/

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

section Point

variable {d : ℕ} {X Y Z P Q F G U V g K : Frame d} {C H B δ : ℝ}
    {s t r u : Block d}

variable {R S W : Frame d} {a : ℝ}
open ChartMove

def point (K : Frame d) (r : Block d) (g X F : Frame d) (t : Block d) :=
  localPoint g F (back K r X) t

theorem reconstruct (h : Carries K r g X F C)
    (hc : 0 ≤ C) (ht : Fading t a) (ha : 0 ≤ a) (he : anchorLimit d a C ≤ 1/2) :
    let V := patch (g * anchor t (mesh t F))
    let U := back K r X
    let Z := point K r g X F t
    (∃ Q, Split (g * anchor t (mesh t F)) V Q) ∧ U = V * turn t Z ∧
      CutRecovery.Lower Z ∧ Bound Z (chartBound d C) := by
  obtain ⟨U,hu,hf⟩ := h
  obtain ⟨P,hp,hb⟩ := hf.lift
  have hh : Split (g * F) U P := ⟨hf.second,hb.above,hp⟩
  obtain ⟨V,Q,hv,hh'⟩ := bounded_anchor hh hb hf.first hc ht ha he
  dsimp only [point,localPoint]
  rw [patch_eq hv,read_back hu]
  refine ⟨⟨Q,hv⟩,?_,scale_lower _ (lower_mul (lower_inv hv.lower) hf.second),hh'⟩
  rw [turn_scale,mul_inv_cancel_left]

lemma cancel_point (he : mesh t F = mesh t G) :
    (point K r g X F t)⁻¹ * point K r g Y G t = scale (stack r t) (X⁻¹ * Y) := by
  rw [point,point,localPoint,localPoint,he,scale_relative]
  rw [show ∀ A B W : Frame d, (W⁻¹ * A)⁻¹ * (W⁻¹ * B) = A⁻¹ * B from
    fun A B W ↦ by simp [mul_assoc],FlagTiles.cancel,scale_stack]

def spanBound (d : ℕ) (C δ : ℝ) :=
  (d:ℝ) * (chartBound d C * (δ * FlagTiles.diameter d))

theorem movement (hx : Carries K r g X F C) (hy : Carries K r g Y G C)
    (hf : mesh u X = mesh u Y) (hl : mesh t F = mesh t G)
    (hg : Gap u (stack r t) δ) (hd : 0 ≤ δ)
    (hc : 0 ≤ C) (ht : Fading t a) (ha : 0 ≤ a) (he : anchorLimit d a C ≤ 1/2) :
    dist (picture (point K r g X F t)) (picture (point K r g Y G t)) ≤ spanBound d C δ := by
  have hb := (reconstruct hx hc ht ha he).2.2.2
  have hh := changes hx.initial hy.initial hf hg hd
  rw [scale_relative,← cancel_point (K := K) (g := g) hl] at hh
  exact difference hb (chart_nn _ _) hh (mul_nonneg hd (diameter_nn _))

end Point

end LocalTiles
end
