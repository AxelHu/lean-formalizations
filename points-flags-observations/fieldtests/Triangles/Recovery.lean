import Triangles.Key
import Triangles.Selection

/-! # A point determines its adapted frame -/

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

section Recovery

open Fibres LocalTest.Masked.CutRecovery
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
variable {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
open Module Mesh
variable [MeasurableMul₂ G] [PseudoMetricSpace Y]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableSpace (E →L[ℝ] Block d)] [BorelSpace (E →L[ℝ] Block d)]
    {B : G → E →L[ℝ] E} {F : Y → E} {J : Ξ → E →L[ℝ] Block d}
    {c : Block (finrank ℝ E)} {f : Ξ × Y → Block d} {D t : ℝ}
    {o : Ξ → Block d} {z : G → E}

open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery
open LocalTest.Masked.Typical
variable {k l : ℕ} {q : Rates k} {X : Ξ × (ℕ → A) → Frame d}
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {R P : Ξ × A → Ξ}
    {H : Form d (Ξ × A)} {e : Block d} {g : ℝ}

/-- Recovery of the entire compatible frame from the observed point.
The row approximations, the small list of possible images on a fibre and
the scalar signal come from one triangular single-letter action. -/
theorem frame_from_point (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal q.s) (hs : 0 ≤ q.s)
    (hB : Measurable B) (hF : Measurable F)
    (ha : ∀ P y, F (P • y) = z P + B P (F y))
    (hJ : Measurable J) (hf : Measurable f)
    (hchart : ∀ a y, f (a,y) = o a + J a (F y))
    (hz : ∀ᵐ a ∂ν, ControlsDistance f a) (hl : ∀ᵐ w ∂iid p, Mesh.Lower (iid p) v q.D w)
    (h : ∀ᵐ w ∂iid p, ∀ i, Tendsto (fun n ↦
      log (axisLength (B (position L (takeWord n w))) i) / n) atTop (𝓝 (-c i)))
    (hx : BorelFrame X) (hR : Measurable R) (hν : (ν.prod p).map R = ν)
    (hInv : Measurable P)
    (hinv : ∀ᵐ x ∂ν.prod (iid p), P (R (x.1,letter x),letter x) = x.1)
    (herg : Ergodic (walk R) (ν.prod (iid p)))
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hg : 0 < g) (gaps : Gaps e g)
    (h₀ : 0 < k) (hk : k < d) (hu : 0 < q.u) (ht : 0 < t)
    (hp : 0 < q.margin) (hb : payment c q.u = q.boxes)
    (hc : q.c ≤ q.t) (hu' : q.u ≤ q.t) (hsplit : Split hk.le q e)
    (hP : ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p)
      (fun w ↦ head hk.le f v (x.1,w)) q.q x.2)
    (hh : l ≤ d) (ht' : ∀ i : Fin d, l ≤ i.val → t ≤ e i)
    (hnd : ∀ i j : Fin d, i.val+1 = j.val → ¬∃ b : Ξ × Block l → ℝ, Measurable b ∧
      ∀ᵐ x ∂ν.prod (iid p), b (x.1,head hh f v x) = simple X i j x)
    (hbill : q.s + payment c t ≤ q.D*t) :
    ∀ᵐ a ∂ν, ∃ Q : Y → Frame d, BorelFrame Q ∧ ∀ᵐ w ∂iid p, X (a,w) = Q (v w) := by
  obtain ⟨S,hS,models⟩ := all_models hR herg hf hv hx hstep hint hmean
  have C := headChart hh hR hInv hinv hf hv hstep
  have W := triangular (head hh f v) hstep hint
  have hX : ∀ᵐ w ∂ν.prod (iid p), CutRecovery.Lower (X w) :=
    hstep.mono fun _ h' ↦ h'.first
  refine Signal.critical_frame hL hv he hm hi hs hB hF ha hJ hf hchart hz hl h hx hX h₀ hk
    hu ht hp hb hc hu' hR hν (head_m hk.le hf hv) hP C herg W hnd (half_pos hg)
    hbill hS ?_
  intro a₀ ha₀ N hN
  exact ae_of_all _ fun x hx' ↦ ⟨(models N x hx').rows hN hf hg gaps hk.le hsplit,
    (models N x hx').aligned hN gaps hh ht' (half_pos hg) (half_lt_self hg) ha₀⟩

end Recovery

end Triangles
end
