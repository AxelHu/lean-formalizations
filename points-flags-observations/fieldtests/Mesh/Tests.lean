import Mesh.Transverse
import Likelihood.Frame

/-! # The point-scale prices and the first graph -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Mesh
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut

section FixedPrice

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → Y} {f : Ξ × Y → Block d} {D a : ℝ}

open Likelihood
variable {W : ℕ → Type*} {w : ∀ n, Ω → W n}

/-- Separate exponents for the number of reports per prefix and the inverse
mass of a report. They need not differ by the first-letter information. -/
def Prices (μ : Measure Ω) (b : Ω → Y) (w : ∀ n, Ω → W n)
    {C : Type*} (label : ℕ → Y → C) (B R : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ S : ℕ → Set Ω, Tendsto (fun n ↦ μ (S n)ᶜ) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Cells μ (label n ∘ b) (w n) (S n)
      (mass ((B+η)*n)) (mass ((η-R)*n))

def label (f : Ξ × Y → Block d) (z : Ξ) (t : ℝ) (n : ℕ) (y : Y) :=
  report f t n (z,y)

variable [PseudoMetricSpace Y] [MeasurableSingletonClass Ξ] {z : Ξ}

theorem Patches.prices (h : Patches (Measure.dirac z) μ b f w c t)
    (hf : Measurable f) (hb : Measurable b)
    (hz : ControlsDistance f z) (hl : ∀ᵐ x ∂μ, Lower μ b D x) (ht : 0 < t) :
    Prices μ b w (label f z t) (payment c t) (D*t) := by
  intro η hη
  obtain ⟨S,hS,hc⟩ := h.probabilities hf hb (by rwa [ae_dirac_eq,Filter.eventually_pure]) hl ht hη
  have hm : Measurable (Prod.mk z : Ω → Ξ × Ω) := measurable_const.prodMk measurable_id
  refine ⟨fun n ↦ Prod.mk z ⁻¹' S n,?_,?_⟩
  · have hu := ENNReal.tendsto_ofReal hS
    rw [ENNReal.ofReal_zero] at hu
    apply hu.congr'
    filter_upwards [hc] with n hn
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),Measure.dirac_prod,
      Measure.map_apply hm hn.1.compl]
    rfl
  filter_upwards [hc] with n hn
  have h' := hn.2
  rw [ae_dirac_eq,Filter.eventually_pure,available,sub_add_cancel] at h'
  exact h'

end FixedPrice

section GraphPrice

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}

open LocalTest.Masked.Atlas Likelihood
open LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
variable {d : ℕ} {F : (ℕ → A) → Frame d}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] {m₀ : A → M}
    {U : A × Y → Y}
variable {C : Type*} [MeasurableSpace C] [MeasurableEq C]
    {k : ℕ} {j : Fin k} {q : Rates k} {ψ : ℕ → Y → C} {X : (ℕ → A) → ℝ}

/-- The shape of a graph test, without any bound on the number or masses
of reports. Lengths can depend on the entry, tolerance and slack. -/
def GraphTest (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (ψ : ℕ → Y → C) (q : Rates k) (j : Fin k) (X : (ℕ → A) → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → q.loss * η < q.margin →
    ∃ (N : ℕ → ℕ) (P : ∀ a, Survey k (ℕ → A) Y (Fin (N a) → A) C),
      Tendsto N atTop atTop ∧
      (∀ᶠ a in atTop, (P a).sizes = q.scales η (N a) ∧ (P a).word = takeWord (N a) ∧
        (P a).label = ψ (N a) ∧ (P a).Accurate v j X δ ∧ (P a).Geometry v ∧
        (P a).Spread (iid p)) ∧
      Tendsto (fun a ↦ iid p (P a).goodᶜ) atTop (𝓝 0)

theorem GraphTest.resolves (H : GraphTest p v ψ q j X)
    (hb : Prices (iid p) v takeWord ψ q.boxes (q.D * q.u))
    (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal q.s)
    (hs : 0 ≤ q.s) (hp : 0 < q.margin) (δ : ℝ) (hd : 0 < δ) :
    NoGap (iid p) hv X δ := by
  obtain ⟨η,hη,hg⟩ := q.small_loss hp
  obtain ⟨N,P,hN,ht,hf⟩ := H δ hd η hη hg
  obtain ⟨S,hS,hc⟩ := hb η hη
  obtain ⟨ha,hq⟩ := prefix_bound hv hU he hm hi hs (lt_add_of_pos_right q.s hη)
  have hx : Tendsto (fun n ↦ iid p (Likelihood.pass p v (q.s+η) n)ᶜ) atTop (𝓝 0) :=
    Likelihood.discard (pass_m p hv (q.s+η)) hq
  have hgood := Likelihood.retain hf (hS.comp hN)
  have hzero := (hgood.add ((hgood.add ((mass_zero (neg_neg_of_pos hη)).comp hN)).add
    (hx.comp hN))).add ((q.vanishes hd hg).comp hN)
  simp only [zero_add,Function.comp_def] at hzero
  unfold NoGap Measure.real
  refine (congrArg ENNReal.toReal (nonpos_iff_eq_zero.mp ?_)).trans ENNReal.toReal_zero
  apply ge_of_tendsto hzero
  filter_upwards [ht,hN.eventually hc] with a hP hz
  obtain ⟨hsc,hw,hl,h₁,h₂,h₃⟩ := hP
  have h₄ : Cells (iid p) ((P a).label ∘ v) (P a).word (S (N a))
      (P a).sizes.count (P a).sizes.light := by
    rw [hsc,hw,hl]
    rw [mul_comm q.D] at hz
    exact hz
  have hu : Ceiling (iid p) v (P a).word (Likelihood.pass p v (q.s+η) (N a))
      ((iid p).map (P a).word) (P a).sizes.density := by
    rw [hsc,hw]
    exact Likelihood.ceiling hv (ha _) _
  have h' := trimmed_transverse hv hd h₁ h₂ h₃ h₄ (pass_m p hv _ _) hu
  rw [hsc,q.trimmed] at h'
  exact h'

end GraphPrice

section Panels

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}

open LocalTest.Masked.Atlas Likelihood
open LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
variable {d : ℕ} {F : (ℕ → A) → Frame d}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] {m₀ : A → M}
    {U : A × Y → Y}
variable {C : Type*} [MeasurableSpace C] [MeasurableEq C]
    {k : ℕ} {j : Fin k} {q : Rates k} {ψ : ℕ → Y → C} {X : (ℕ → A) → ℝ}

def Panels (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (F : (ℕ → A) → Frame d) (ψ : ℕ → Y → C) (q : Rates k) : Prop :=
  ∀ i j : Fin d, k ≤ i.val → ∀ hj : j.val < k,
    GraphTest p v ψ q ⟨j.val,hj⟩ (fun w ↦ proj (F w) k i j)

theorem Panels.visible (H : Panels p v F ψ q)
    (hb : Prices (iid p) v takeWord ψ q.boxes (q.D * q.u))
    (hv : Measurable v) (hf : BorelFrame F) (hF : ∀ᵐ w ∂iid p, CutRecovery.Lower (F w))
    (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal q.s)
    (hs : 0 ≤ q.s) (hp : 0 < q.margin) : Visible (iid p) v F k := by
  apply visible_of_graph hF
  intro i j hi' hj
  exact read_slope hv (proj_m hf _ _ _)
    ((H i j hi' hj).resolves hb hv hU he hm hi hs hp)

end Panels

end Mesh
end
