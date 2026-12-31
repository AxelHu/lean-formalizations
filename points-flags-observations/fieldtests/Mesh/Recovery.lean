import Mesh.Adjacent
import Mesh.Column

/-! # Recovering the whole frame from the affine point -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Mesh
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut

section OperatorFrame

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ}
variable {U : A × Y → Y} {d : ℕ}

variable {G : Type*} [Group G] [MeasurableSpace G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M]
    {m₀ : A → M}

open LocalTest.Masked.FirstCut
variable {Ξ : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
open Module Likelihood
variable [MeasurableMul₂ G] [PseudoMetricSpace Y]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableSpace (E →L[ℝ] Block d)] [BorelSpace (E →L[ℝ] Block d)]
    {B : G → E →L[ℝ] E} {F : Y → E} {J : Ξ → E →L[ℝ] Block d}
    {c : Block (finrank ℝ E)} {f : Ξ × Y → Block d} {D t : ℝ}
    {o : Ξ → Block d} {z : G → E}

open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
variable {V : ℕ → Type*} [∀ a, MeasurableSpace (V a)] [∀ a, StandardBorelSpace (V a)]
    {k r : ℕ} {q : Rates k} {X : (ℕ → A) → Frame r} {a : Ξ}

/-- Two grids of the actual affine point. The first depth gives one plane,
the second propagates it. The second can have strictly positive rate loss. -/
theorem operator_frame (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal q.s) (hs : 0 ≤ q.s)
    (hB : Measurable B) (hF : Measurable F)
    (ha : ∀ P y, F (P • y) = z P + B P (F y))
    (hJ : Measurable J) (hf : Measurable f)
    (hchart : ∀ a y, f (a,y) = o a + J a (F y))
    (hz : ControlsDistance f a) (hl : ∀ᵐ w ∂iid p, Mesh.Lower (iid p) v q.D w)
    (h : ∀ᵐ w ∂iid p, ∀ i, Tendsto (fun n ↦
      log (axisLength (B (position L (takeWord n w))) i) / n) atTop (𝓝 (-c i)))
    (hx : BorelFrame X) (hX : ∀ᵐ w ∂iid p, CutRecovery.Lower (X w))
    (h₀ : 0 < k) (hk : k < r) (hu : 0 < q.u) (ht : 0 < t)
    (hp : 0 < q.margin) (hb : payment c q.u = q.boxes)
    (hg : Panels p v X (label f a q.u) q)
    (hn : Neighbors V p v X (label f a t) (q.s+payment c t-q.D*t)) :
    ∃ R : Y → Frame r, BorelFrame R ∧ ∀ᵐ w ∂iid p, X w = R (v w) := by
  have hU : Measurable (fun z : A × Y ↦ L z.1 • z.2) :=
    (hL.comp measurable_fst).smul measurable_snd
  have hw := affine_patches hL hv he hB hF ha hJ hchart h (Measure.dirac a)
  have h₁ := (hw q.u).prices hf hv hz hl hu
  rw [hb] at h₁
  have h₂ := (hw t).prices hf hv hz hl ht
  exact from_one_cut hx hX (hn.angles h₂ hv hx hU he hm hi hs) h₀ hk
    (hg.visible h₁ hv hx hX hU he hm hi hs hp)

end OperatorFrame

end Mesh
end
