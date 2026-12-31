import LocalTiles.Application

/-! # Interchange of sampled information under two-way lists -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FieldTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials
open FlagWindows

section Comparison

variable {Ω Y V W U : Type*} [MeasurableSpace Ω] {v : Ω → Y}
    {E : Set Ω} {x : Ω} {R : Ω → V} {S : Ω → W} {Q : Ω → U} {c t : ℝ}

omit [MeasurableSpace Ω] in
lemma keep_label (h : MeshCounts.On E v R S c) (Q : Ω → U) :
    MeshCounts.On E v (pair R Q) (pair S Q) c :=
  LocalTiles.mapped (LocalTiles.side h Prod.fst (fun _ _ ↦ rfl))
    (fun _ z s ↦ (s,z.2)) (fun _ _ ↦ rfl)

lemma close_loss {p : Measure Ω} [IsFiniteMeasure p] (hx : seen p (pair R S) x)
    (hs : extra p R S x ≤ c) (hr : extra p S R x ≤ c) :
    |loss p R x - loss p S x| ≤ c := by
  have ha := nonnegative hx
  have hb := nonnegative (MeshCounts.flip_seen hx)
  unfold extra at *
  exact abs_le.mpr ⟨by linarith only [hs,hb,flip_loss p R S x],
    by linarith only [hr,ha,flip_loss p R S x]⟩

lemma close_extra {p : Measure Ω} [IsFiniteMeasure p] (hx : seen p (pair R S) x)
    (hy : seen p (pair (pair R Q) (pair S Q)) x)
    (h₁ : extra p R S x ≤ c) (h₂ : extra p S R x ≤ c)
    (h₃ : extra p (pair R Q) (pair S Q) x ≤ c) (h₄ : extra p (pair S Q) (pair R Q) x ≤ c) :
    |extra p R Q x - extra p S Q x| ≤ 2*c := by
  have ha := close_loss hx h₁ h₂
  have hb := close_loss hy h₃ h₄
  unfold extra
  rw [show (loss p (pair R Q) x - loss p R x) - (loss p (pair S Q) x - loss p S x) =
    (loss p (pair R Q) x - loss p (pair S Q) x) - (loss p R x - loss p S x) by ring]
  exact (abs_sub _ _).trans (by linarith only [ha,hb])

end Comparison

section Deviation

variable {Ω Y V W U : Type*} [MeasurableSpace Ω] {v : Ω → Y}
    {E : Set Ω} {x : Ω} {R : Ω → V} {S : Ω → W} {Q : Ω → U} {c t : ℝ}

/-- The price of interchanging the two records, allowing either one
to be part of the conditioning for a third report. -/
structure Exchangeable (p : Measure Ω) (R : Ω → V) (S : Ω → W) (Q : Ω → U)
    (x : Ω) (c : ℝ) : Prop where
  left : extra p R S x ≤ c
  right : extra p S R x ≤ c
  surprise : |loss p R x - loss p S x| ≤ c
  joint : |loss p (pair R Q) x - loss p (pair S Q) x| ≤ c
  condition : |extra p R Q x - extra p S Q x| ≤ 2*c

lemma Exchangeable.mono {p : Measure Ω} (h : Exchangeable p R S Q x c) (hc : c ≤ t) :
    Exchangeable p R S Q x t :=
  ⟨h.left.trans hc,h.right.trans hc,h.surprise.trans hc,h.joint.trans hc,
    h.condition.trans (by linarith only [hc])⟩

variable [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Ω] [StandardBorelSpace Ω]
    [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    [MeasurableSpace W] [Countable W] [MeasurableSingletonClass W]
    [MeasurableSpace U] [Countable U] [MeasurableSingletonClass U]

theorem interchange (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hv : Measurable v) (he : MeasurableSet E) (hr : Measurable R)
    (hs : Measurable S) (hq : Measurable Q)
    (ha : MeshCounts.On E v R S c) (hb : MeshCounts.On E v S R c) (t : ℝ) :
    μ {x | ¬(x ∈ E →
      Exchangeable (post μ v x) R S Q x (c+t))} ≤ 4*mass (-t) := by
  have h₁ := MeshCounts.bound μ hv he hr hs ha t
  have h₂ := MeshCounts.bound μ hv he hs hr hb t
  have h₃ := MeshCounts.bound μ hv he (pair_m hr hq) (pair_m hs hq) (keep_label ha Q) t
  have h₄ := MeshCounts.bound μ hv he (pair_m hs hq) (pair_m hr hq) (keep_label hb Q) t
  simp only [← Classical.not_imp] at h₁ h₂ h₃ h₄
  have hh := four μ h₁ h₂ h₃ h₄ (fun _ u w r s ↦ And.intro u (And.intro w (And.intro r s)))
  refine (measure_mono_ae ?_).trans hh
  filter_upwards [post_positive μ hv (pair_m hr hs),
    post_positive μ hv (pair_m (pair_m hr hq) (pair_m hs hq))] with x hx hy
  intro hx' h
  apply hx'
  intro he
  obtain ⟨a,b,r,s⟩ := h
  exact ⟨a he,b he,close_loss hx (a he) (b he),close_loss hy (r he) (s he),
    close_extra hx hy (a he) (b he) (r he) (s he)⟩

theorem deviation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hv : Measurable v) (he : MeasurableSet E) (hr : Measurable R)
    (hs : Measurable S) (hq : Measurable Q)
    (ha : MeshCounts.On E v R S c) (hb : MeshCounts.On E v S R c) (t : ℝ) :
    μ {x | ¬(x ∈ E →
      |extra (post μ v x) R Q x - extra (post μ v x) S Q x| ≤ 2*(c+t))} ≤ 4*mass (-t) := by
  refine (measure_mono ?_).trans (interchange μ hv he hr hs hq ha hb t)
  intro x hx hh
  exact hx (fun h ↦ (hh h).condition)

end Deviation

end FieldTrials
end
