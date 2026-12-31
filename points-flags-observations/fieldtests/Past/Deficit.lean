import Past.Cut
import Past.Frame

/-! # Recovering the adapted frame at a strict deficit -/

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

section Deficit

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

set_option maxHeartbeats 1500000 in
theorem deficit_frame {s : ℝ} {ξ : (ℕ → A) → Ξ} (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal s) (hs : 0 < s)
    (hB : Measurable B) (hF : Measurable F)
    (ha : ∀ P y, F (P • y) = z P + B P (F y))
    (hJ : Measurable J) (hf : Measurable f)
    (hchart : ∀ a y, f (a,y) = o a + J a (F y))
    (hz : ∀ᵐ a ∂ν, ControlsDistance f a) (hl : ∀ᵐ w ∂iid p, Mesh.Lower (iid p) v (lyapunov e s) w)
    (h : ∀ᵐ w ∂iid p, ∀ i, Tendsto (fun n ↦
      log (axisLength (B (position L (takeWord n w))) i) / n) atTop (𝓝 (-c i)))
    (hx : BorelFrame X) (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hd : 2 ≤ d) (he' : StrictMono e) (hp : ∀ i, 0 < e i)
    (hc : ∀ r : ℝ, payment c r = payment e r)
    (hsub : s < prefixSum e (le_refl d))
    (hP : ∀ (k : ℕ) (_ : 0 < k) (hk : k < d), ∀ᵐ x ∂ν.prod (iid p),
      Mesh.Lower (iid p) (fun w ↦ head hk.le f v (x.1,w)) (min (k:ℝ) (lyapunov e s)) x.2)
    (hn : ∀ l : Fin d, prefixSum e l.isLt.le < s → Edge e s (lyapunov e s) l →
      Adjacent p ν l.isLt.le X f v) :
    ∀ᵐ a ∂ν, ∃ Q : Y → Frame d, BorelFrame Q ∧ ∀ᵐ w ∂iid p, X (a,w) = Q (v w) := by
  obtain ⟨g,hg,hgaps⟩ := common_gap he' hd
  obtain ⟨l,hl',edge⟩ := locate he'.monotone hp hs hsub
  obtain ⟨i,j,hij,hpos⟩ := cut hd he' edge
  have hk : 0 < j.val := by omega
  have hf₀ : floorIndex j ≤ j := Fin.le_def.mpr (Nat.zero_le _)
  have hbox : payment c (e i) = (plan e s (lyapunov e s) i j).boxes :=
    (hc _).trans (before he'.monotone hij)
  have hbill := (congrArg (s + ·) (hc (e l))).trans edge.balance
  exact frame_with_past (q := plan e s (lyapunov e s) i j) (t := e l)
    hL hv he hm hi hs.le hB hF ha hJ hf hchart hz hl h hx a hInv hinv hstep hint hmean
    hg hgaps hk j.isLt (hp i) (hp l) hpos hbox (he'.monotone hf₀)
    (he'.monotone (show i ≤ j from Fin.le_def.mpr (by omega)))
    (Past.split he'.monotone _ _ _ _) (hP j.val hk j.isLt)
    l.isLt.le (fun m hm ↦ he'.monotone (Fin.le_def.mpr hm))
    (hn l hl' edge) hbill.le

end Deficit

section Application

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

set_option maxHeartbeats 1500000 in
theorem from_dense {s : ℝ} {ξ : (ℕ → A) → Ξ} (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : Probe.info (iid p) first v = ENNReal.ofReal s) (hs : 0 < s)
    (hB : Measurable B) (hF : Measurable F)
    (ha : ∀ P y, F (P • y) = z P + B P (F y))
    (hJ : Measurable J) (hf : Measurable f)
    (hchart : ∀ a y, f (a,y) = o a + J a (F y))
    (hz : ∀ᵐ a ∂ν, ControlsDistance f a) (hl : ∀ᵐ w ∂iid p, Mesh.Lower (iid p) v (lyapunov e s) w)
    (h : ∀ᵐ w ∂iid p, ∀ i, Tendsto (fun n ↦
      log (axisLength (B (position L (takeWord n w))) i) / n) atTop (𝓝 (-c i)))
    (hx : BorelFrame X) (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hd : 2 ≤ d) (he' : StrictMono e) (hp : ∀ i, 0 < e i)
    (σ : Fin d ≃ Fin (finrank ℝ E)) (hc : ∀ i, c (σ i) = e i)
    (hsub : s < prefixSum e (le_refl d))
    (hP : ∀ (k : ℕ) (_ : 0 < k) (hk : k < d), ∀ᵐ x ∂ν.prod (iid p),
      Mesh.Lower (iid p) (fun w ↦ head hk.le f v (x.1,w)) (min (k:ℝ) (lyapunov e s)) x.2)
    (hn : ∀ l : Fin d, prefixSum e l.isLt.le < s →
      DenseFibres p ν l.isLt.le X f v) :
    ∀ᵐ a ∂ν, ∃ Q : Y → Frame d, BorelFrame Q ∧ ∀ᵐ w ∂iid p, X (a,w) = Q (v w) := by
  let m : A → Unit := fun _ ↦ ()
  have hm : Measurable m := measurable_const
  have h₁ : excess (iid p) (marks m) first v = ENNReal.ofReal s := by
    rw [Probe.trivial_base (measurable_marks hm) measurable_first hv,hi]
  exact deficit_frame hL hv he hm h₁ hs hB hF ha hJ hf hchart hz hl h hx a hInv hinv
    hstep hint hmean hd he' hp (same_cost σ hc) hsub hP
    (fun l hl _ ↦ (hn l hl).adjacent hf hv)

end Application

end Past
end
