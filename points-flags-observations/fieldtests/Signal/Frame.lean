import Signal.Conditioning

/-! # Propagation at the critical sampling depth -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Signal
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions

section ReadFrame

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
variable {k r : ℕ} {q : Rates k} {X : Ξ × (ℕ → A) → Frame r}
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {R : Ξ × A → Ξ}
    {H : Type*} [MeasurableSpace H] [StandardBorelSpace H]
    {T : Ξ × (ℕ → A) → Block k} {U₀ : Ξ × (ℕ → A) → H}
    {ι : Type*} [Countable ι] {S : ι → ℕ → Set (Ξ × (ℕ → A))}
    {r₀ : ℝ}

/-- Affine propagation with zero asymptotic residual cost. No rate or
nonconcentration assumption for a simple entry occurs in this statement. -/
theorem critical_frame (hL : Measurable L) (hv : Measurable v)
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
    (hx : BorelFrame X) (hX : ∀ᵐ w ∂ν.prod (iid p), CutRecovery.Lower (X w))
    (h₀ : 0 < k) (hk : k < r) (hu : 0 < q.u) (ht : 0 < t)
    (hp : 0 < q.margin) (hb : payment c q.u = q.boxes)
    (hc : q.c ≤ q.t) (hu' : q.u ≤ q.t)
    (hR : Measurable R) (hν : (ν.prod p).map R = ν)
    (hT : Measurable T) (hP : ∀ᵐ x ∂ν.prod (iid p),
      Mesh.Lower (iid p) (fun w ↦ T (x.1,w)) q.q x.2)
    (C : Chart ν p R (key U₀)) (herg : Ergodic (walk R) (ν.prod (iid p)))
    (W : Triangular (ν.prod (iid p)) (key U₀) (walk R) letter X)
    (hnd : ∀ i j : Fin r, i.val+1 = j.val → ¬∃ b : Ξ × H → ℝ, Measurable b ∧
      ∀ᵐ x ∂ν.prod (iid p), b (x.1,U₀ x) = simple X i j x)
    (hr : 0 < r₀) (hbill : q.s + payment c t ≤ q.D*t)
    (hS : ∀ j, Mesh.Large (ν.prod (iid p)) (S j))
    (hgeom : ∀ a₀ : ℝ, 0 < a₀ → ∀ N : ℕ → ℕ, Tendsto N atTop atTop → ∀ᵐ a ∂ν,
      (∀ j, Mesh.Large (iid p) (fun i ↦ Prod.mk a ⁻¹' S j (N i))) →
      Rows p v (fun y ↦ f (a,y)) R T N a q X ∧
      Aligned p v (fun y ↦ f (a,y)) R U₀ X N a t r₀ a₀) :
    ∀ᵐ a ∂ν, ∃ Q : Y → Frame r, BorelFrame Q ∧ ∀ᵐ w ∂iid p, X (a,w) = Q (v w) := by
  obtain ⟨b₀,hb₀,hcap⟩ := simple_caps C hR hν herg hx
    (fun _ _ h ↦ W.adjacent (C.record hR hν) hX h) hnd hr
  have ho : Measurable U₀ := measurable_snd.comp C.observable
  have hn := half_pos hb₀
  have hgap : q.s+payment c t-q.D*t < b₀-b₀/2 := by linarith only [hbill,hb₀]
  exact Fibres.recover hL hv he hm hi hs hB hF ha hJ hf hchart hz hl h hx hX h₀ hk
    hu ht hp hb hc hu' hR hν hT hP ho hcap hn hgap hS (hgeom _ hn)

end ReadFrame

end Signal
end
