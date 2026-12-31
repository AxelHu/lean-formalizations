import Triangles.Estimates
import Triangles.Inversion

/-! # The row of the true prefix -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Triangles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical

section SampleWord

open Matrix

/-- Typical input on a single path. Only the two frames at the endpoints
and the fresh point are truncated. -/
structure Sample {d : ℕ} (c : Block d) (α : ℝ) (n : ℕ) (U K T : Frame d)
    (s b z y : Block d) : Prop where
  start : CutRecovery.Lower U
  link : Join U K T s
  point : y = b + (K.val * Matrix.diagonal s) *ᵥ z
  rates : Spectral c s α n
  U₁ : Bound U.val (scale α n)
  U₂ : Bound U.inv (scale α n)
  T₁ : Bound T.val (scale α n)
  T₂ : Bound T.inv (scale α n)
  tail : ∀ i, |z i| ≤ scale α n

lemma raise {V : Atlas.Square (Fin d)} (hv : Bound V (scale α n)) :
    Bound V (normAt α n) := fun i j ↦ (hv i j).trans (grow_le _ _)

namespace Sample

variable {d k l n : ℕ} {α g δ η r t L : ℝ} {q : Rates k}
    {c s b z y : Block d} {U K T : Frame d}

variable (h : Sample c α n U K T s b z y) (hg : Gaps c g)
    (hv : axisError d α g n ≤ scale α n)
include h hg hv

lemma bounds : Bound K.val (normAt α n) ∧ Bound K.inv (normAt α n) :=
  word_bounds h.link h.start (pos _ _).le (pos _ _).le
    h.U₁ h.U₂ h.T₁ h.T₂ (h.rates.fast hg) hv

theorem axes (i j : Fin d) :
    Approx U K T s i j (schedule α g (c j-c i) n) := by
  obtain ⟨h₁,h₂⟩ := h.bounds hg hv
  exact ⟨h.link,h.start,h₁,h₂,raise h.T₁,raise h.T₂,h.rates.fast hg,
    by simpa only [schedule,neg_sub] using (h.rates.ratio j i).1,
    by simpa only [schedule,neg_sub] using (h.rates.ratio j i).2⟩

lemma plot (k : ℕ) (i j : Fin d) :
    |proj U k i j - proj K k i j| ≤
      (d:ℝ) * (2 * ((d:ℝ) *
        (normAt α n * scale (-g+2*α) n * normAt α n)) * normAt α n) := by
  obtain ⟨h₁,h₂⟩ := h.bounds hg hv
  exact graph_error h.link (normAt_pos _ _).le (pos _ _).le h₁ h₂
    (raise h.T₁) (raise h.T₂) (raise h.U₂) (h.rates.fast hg) k i j

theorem nearby {T' U' : Frame d} {z' y' : Block d} (hl : l ≤ d)
    (h' : Sample c α n U' K T' s b z' y')
    (ht : ∀ i : Fin d, l ≤ i.val → t ≤ c i)
    (he : Triangles.start hl z = Triangles.start hl z') :
    dist y y' ≤ 2*((d:ℝ) * (normAt α n * scale (-t+α) n * normAt α n)) :=
  output_range hl h.link.word h.point h'.point he (normAt_pos _ _).le (pos _ _).le
    (h.bounds hg hv).1 (fun i ↦ (h.tail i).trans (grow_le _ _))
    (fun i ↦ (h'.tail i).trans (grow_le _ _)) (h.rates.tail ht)

end Sample

end SampleWord

section ActualRow

variable {d k n : ℕ} {α g δ η : ℝ} {q : Rates k}
    {c : Block d} {U T : Frame d} {y z : Block d}
    {W : Type*} [MeasurableSpace W] {D : Form d W} {w : W}
    {hk : k ≤ d}

/-- All tolerances for the first readout. -/
structure Accept (d k : ℕ) (q : Rates k) (α g δ η : ℝ) (n : ℕ) : Prop where
  word : axisError d α g n ≤ scale α n
  cost : (k:ℝ)*α ≤ η
  row : (k:ℝ) * (normAt α n * scale (-q.c+α) n) ≤ scale (-q.c+η) n
  size : 2 * ((k:ℝ)*(d*(normAt α n * normAt α n))) ≤ scale η n
  width : (d:ℝ) * (normAt α n * scale (-q.t+α) n * normAt α n) ≤ scale (η-q.t) n/4
  error : (d:ℝ) * (2 * ((d:ℝ) *
        (normAt α n * scale (-g+2*α) n * normAt α n)) * normAt α n) ≤ δ

theorem accept (d : ℕ) (q : Rates k) (hδ : 0 < δ) (hg : 0 < g) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α < a →
      ∀ᶠ n in atTop, Accept d k q α g δ η n := by
  have hp : (0 : ℝ) < k+3 := by positivity
  refine ⟨min (g/5) (η/(k+3)), by positivity, ?_⟩
  intro α hα ha
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha
  have h₃ := (lt_div_iff₀ hp).mp h₂
  have h₄ : 3*α < η := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h₅ : 2*α < η := by linarith
  filter_upwards [diam_bound d (by linarith : 3*α < g), row_bound k q.c h₅,
    graph_norm k d h₅, projected_width d q.t h₄,graph_bound d (by linarith : 5*α < g) hδ]
    with n hv hr hs hw he
  exact ⟨hv,by linarith,hr,hs,hw,he⟩

theorem actual_row (h : Sample c α n U (D.K w) T (D.s w) (D.b w) z y)
    (hg : Gaps c g) (he : Split hk q c)
    (ha : Accept d k q α g δ η n) (i : Fin d) (j : Fin k) :
    w ∈ D.legal hk i q η n ∧
    near (q.scales η n).width (slope hk (D.K w) i) (intercept hk (D.K w) (D.b w) i)
      (start hk y) (y i) ∧
    |proj U k i (Fin.castLE hk j) - slope hk (D.K w) i j| ≤ δ ∧
    start hk y = start hk (D.b w) + (headBlock hk (D.K w) (D.s w)).mulVec (start hk z) := by
  obtain ⟨h₁,h₂⟩ := h.bounds hg ha.word
  have hn := (normAt_pos α n).le
  refine ⟨⟨bill he h.rates h.link.word ha.cost,?_,?_⟩,?_,
    (h.plot hg ha.word k i (Fin.castLE hk j)).trans ha.error,
    leading hk h.link.word h.point⟩
  · intro l
    exact (row_norm hk h₁ hn (h.rates.whole he.base) l).trans ha.row
  · exact (mul_le_mul_of_nonneg_left (slope_norm hk h₁ h₂ hn i) zero_le_two).trans ha.size
  · exact (residual_bound hk h.link.word h.point i hn (pos _ _).le h₁
      (fun i ↦ (h.tail i).trans (grow_le _ _)) (h.rates.tail he.rest)).trans ha.width

end ActualRow

end Triangles
end
