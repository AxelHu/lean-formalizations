import Shorten.Recovery
import Shorten.Planes

/-! # One reference for a geometric flag and all information comparisons -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Shorten
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Likelihood Fibres Mesh

section Transfer

open Past
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {q : Rates k} {s t g : ℝ}
    {J : Ξ → Frame d} {W : (ℕ → A) → Frame d}

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1500000 in
theorem point_flag (hU : Measurable U) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hi : Probe.info (iid p) first v = ENNReal.ofReal s) (hs : 0 < s)
    (hf : Measurable f)
    (hl : ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p) (fun w ↦ f (x.1,v w)) (lyapunov e s) x.2)
    (hx : BorelFrame X) (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hd : 2 ≤ d) (he' : StrictMono e) (hp : ∀ i, 0 < e i)
    (hsub : s < prefixSum e (le_refl d))
    (hP : ∀ (k : ℕ) (_ : 0 < k) (hk : k < d), ∀ᵐ x ∂ν.prod (iid p),
      Mesh.Lower (iid p) (fun w ↦ head hk.le f v (x.1,w)) (min (k:ℝ) (lyapunov e s)) x.2)
    (hn : ∀ l : Fin d, prefixSum e l.isLt.le < s → Edge e s (lyapunov e s) l →
      Adjacent p ν l.isLt.le X f v)
    (ht : ∀ᵐ x ∂ν.prod (iid p), Typical.Upper
      (((J x.1 * X x)⁻¹ * W x.2 : Frame d).val)) :
    ∃ V : Y → Frame d, BorelFrame V ∧ Measurable (fun y ↦ flag (V y)) ∧
      (∀ᵐ w ∂iid p, ∀ i, plane (W w) i = plane (V (v w)) i) ∧
      Probe.info (iid p) first (fun w ↦ (v w,flag (W w))) = ENNReal.ofReal s := by
  have hrec := critical hU hv he hi hs hf hl hx a hInv hinv hstep hint hmean
    hd he' hp hsub hP hn
  obtain ⟨z,⟨Q,hQ,hrec'⟩,htr⟩ := (hrec.and (Measure.ae_ae_of_ae_prod ht)).exists
  let V := fun y ↦ J z * Q y
  have hV : BorelFrame V := left_frame (J z) hQ
  have hout : ∀ᵐ w ∂iid p, flag (W w) = flag (V (v w)) := by
    filter_upwards [hrec',htr] with w hw h
    exact (flag_upper h).trans (by dsimp [V]; rw [hw])
  refine ⟨V,hV,flag_meas hV,hout.mono (fun _ h ↦ flag_planes.mp h),?_⟩
  have hm : Measurable (first : (ℕ → A) → A) := measurable_pi_apply 0
  exact (graph hm hv (flag_meas hV) hout).trans hi

end Transfer

section Joint

open Past
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {q : Rates k} {s t g : ℝ}
    {J : Ξ → Frame d} {W : (ℕ → A) → Frame d}

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1500000 in
theorem from_dense (hU : Measurable U) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hi : Probe.info (iid p) first v = ENNReal.ofReal s) (hs : 0 < s)
    (hf : Measurable f)
    (hl : ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p) (fun w ↦ f (x.1,v w)) (lyapunov e s) x.2)
    (hx : BorelFrame X) (a : Code p ν ξ R)
    (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hd : 2 ≤ d) (he' : StrictMono e) (hp : ∀ i, 0 < e i)
    (hsub : s < prefixSum e (le_refl d))
    (hP : ∀ (k : ℕ) (_ : 0 < k) (hk : k < d), ∀ᵐ x ∂ν.prod (iid p),
      Mesh.Lower (iid p) (fun w ↦ head hk.le f v (x.1,w)) (min (k:ℝ) (lyapunov e s)) x.2)
    (hn : ∀ l : Fin d, prefixSum e l.isLt.le < s →
      DenseFibres p ν l.isLt.le X f v)
    (ht : ∀ᵐ x ∂ν.prod (iid p), ∀ j, plane (W x.2) j = plane (J x.1 * X x) j) :
    ∃ V : Y → Frame d, BorelFrame V ∧ Measurable (fun y ↦ flag (V y)) ∧
      (∀ᵐ w ∂iid p, ∀ i, plane (W w) i = plane (V (v w)) i) ∧
      Probe.info (iid p) first (fun w ↦ (v w,flag (W w))) = ENNReal.ofReal s ∧
      ∀ {Z : Type u} [MeasurableSpace Z] (b : (ℕ → A) → Z), Measurable b →
        Probe.info (iid p) b (fun w ↦ (v w,flag (W w))) = Probe.info (iid p) b v := by
  obtain ⟨V,hV,hm,hpl,hjoint⟩ := point_flag (J := J) (W := W) hU hv he hi hs hf hl
    hx a hInv hinv hstep hint hmean hd he' hp hsub hP
    (fun l h _ ↦ (hn l h).adjacent hf hv)
    (ht.mono fun _ h ↦ flag_iff.mp (flag_planes.mpr h))
  refine ⟨V,hV,hm,hpl,hjoint,?_⟩
  intro Z _ b hb
  exact graph hb hv hm (hpl.mono fun _ h ↦ flag_planes.mpr h)

end Joint

end Shorten
end
