import ChartMove.Lift
import ChartMove.Regular

/-! # Continuing across a small cell from an actual sample -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace ChartMove
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles
open scoped Matrix.Norms.Elementwise

section Neighbor

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset
variable {s t : Block d}
variable {U V : Frame d}

def allowance (d : ℕ) (a b c : ℝ) :=
  c^2*(d*b*radius d (FlagTiles.factor d b*(a*c^2)))

structure Compared (W Z : Frame d) (δ : ℝ) : Prop where
  val : ‖W.val - Z.val‖ ≤ δ
  inv : ‖W.inv - Z.inv‖ ≤ δ

theorem continuation (hp : Cap P c) (hc : 0 ≤ c) (hs : Fading s a) (ha : 0 ≤ a)
    (hz : CutRecovery.Lower Z) (hb : Balanced Z b)
    (he : (d:ℝ)*(FlagTiles.factor d b*(a*c^2)) < 1) :
    ∃ L R, Split (scale s P * Z) L R ∧
      Compared L (turn (diag P) Z) (allowance d a b c) := by
  obtain ⟨Y,Q,h,_,hy⟩ := change_exists hz hb (vanish hs ha hp hc) he
  refine ⟨_,_,normalized_split h,diagonal_bound hp hc (relative_error hy hb),?_⟩
  have hi := diagonal_bound (Y := Y⁻¹) (Z := Z⁻¹) hp hc (relative_error_inv hy hb)
  have h' (V : Frame d) : (turn (diag P) V)⁻¹ = turn (diag P) V⁻¹ :=
    by simp [turn,mul_assoc]
  rw [← h',← h'] at hi
  exact hi

/-- Only X is assumed to have a representation in the new frame.
Both endpoints and the normalized second coordinate are conclusions. -/
theorem neighbor (hx : Split (g*X) U P) (hp : Cap P c) (hc : 0 ≤ c)
    (hs : Fading s a) (ha : 0 ≤ a)
    (hz : CutRecovery.Lower Z) (hb : Balanced Z b)
    (he : (d:ℝ)*(FlagTiles.factor d b*(a*c^2)) < 1) :
    ∃ V Q, Split (g*(X*turn s Z)) V Q ∧
      (scale s (U⁻¹*V)).val = low (scale s P * Z).val ∧
      Compared (scale s (U⁻¹*V)) (turn (diag P) Z) (allowance d a b c) := by
  obtain ⟨L,R,hl,hr⟩ := continuation hp hc hs ha hz hb he
  obtain ⟨hv,hv'⟩ := lift hx hl
  exact ⟨_,_,hv,by rw [hv',hl.identify.2],by rw [hv'];exact hr⟩

end Neighbor

section Anchor

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset
variable {s t : Block d}
variable {U V : Frame d}

theorem part_bound (s : Block d) (hx : CutRecovery.Lower X) :
    CutRecovery.Lower (part s X) ∧ Balanced (part s X) (size d) := by
  have ht := scale_lower s hx
  have hz := rest_lower ht
  have hs := zero_le_one.trans (size_ge d)
  let Z := rest (scale s X)
  have h₁ : Bound Z (size d) := (bounded hz (fractional ht)).mono (size_ge d)
  have h₂ : Bound Z⁻¹ (size d) := inverse_bound hz (fractional ht)
  exact ⟨hz,(small_iff (X := Z) hs).mpr h₁,(small_iff (X := Z⁻¹) hs).mpr h₂⟩

lemma original (s : Block d) (X : Frame d) :
    X * turn s (part s X)⁻¹ = anchor s (mesh s X) := by
  have he : turn s (part s X)⁻¹ = (turn s (part s X))⁻¹ := by
    simp [turn,mul_assoc]
  rw [he]
  exact (mul_inv_eq_iff_eq_mul.mpr (tile s X))

lemma Compared.swap (h : Compared W Z δ) : Compared W⁻¹ Z⁻¹ δ := ⟨h.inv,h.val⟩

def anchorLimit (d : ℕ) (a c : ℝ) :=
  (d:ℝ) * (FlagTiles.factor d (size d) * (a*c^2))

theorem anchor_exists (hX : CutRecovery.Lower X) (hx : Split (g*X) U P)
    (hp : Cap P c) (hc : 0 ≤ c) (hs : Fading s a) (ha : 0 ≤ a)
    (he : anchorLimit d a c < 1) :
    ∃ V Q, Split (g * anchor s (mesh s X)) V Q ∧
      Compared (scale s (V⁻¹ * U)) (turn (diag P) (part s X))
        (allowance d a (size d) c) := by
  obtain ⟨hz,hb⟩ := part_bound s hX
  obtain ⟨V,Q,hv,_,hr⟩ := neighbor hx hp hc hs ha (lower_inv hz) hb.swap he
  rw [original] at hv
  have hf := hr.swap
  rw [show (scale s (U⁻¹ * V))⁻¹ = scale s (V⁻¹ * U) by simp [FlagTiles.scale,mul_assoc],
    show (turn (diag P) (part s X)⁻¹)⁻¹ = turn (diag P) (part s X) by simp [turn,mul_assoc]] at hf
  exact ⟨V,Q,hv,hf⟩

end Anchor

end ChartMove
end
