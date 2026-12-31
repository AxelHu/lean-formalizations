import Past.Coordinates
import Past.Reference

/-! # One-step recovery with a coded reference -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Past
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Framed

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

theorem frame_with_past {ξ : (ℕ → A) → Ξ} (hL : Measurable L) (hv : Measurable v)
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
    (hx : BorelFrame X) (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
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
    (hnd : Adjacent p ν hh X f v)
    (hbill : q.s + payment c t ≤ q.D*t) :
    ∀ᵐ a ∂ν, ∃ Q : Y → Frame d, BorelFrame Q ∧ ∀ᵐ w ∂iid p, X (a,w) = Q (v w) := by
  exact frame_from_point hL hv he hm hi hs hB hF ha hJ hf hchart hz hl h hx a.measurable
    a.stationary hInv (a.backward hinv) a.ergodic hstep hint hmean hg gaps h₀ hk hu ht
    hp hb hc hu' hsplit hP hh ht' (hnd.unreadable hx hf hv) hbill

end Framed

end Past
end
