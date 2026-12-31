import Likelihood.Information
import FirstCut.Tests

/-! # The initial visible cut from geometry and one-letter information -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Likelihood
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u

section Trimming

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : ℕ → Set Ω}

theorem discard (h : ∀ n, MeasurableSet (A n))
    (hu : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ A n) :
    Tendsto (fun n ↦ μ (A n)ᶜ) atTop (𝓝 0) := by
  let F := fun n ↦ ((A n)ᶜ).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hc : Tendsto (fun n ↦ ∫⁻ x, F n x ∂μ) atTop
      (𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂μ)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ measurable_const.indicator (h n).compl)
    · intro n
      exact ae_of_all _ (fun x ↦ indicator_le_self _ _ _)
    · simp
    filter_upwards [hu] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    exact (indicator_of_notMem (show x ∉ (A n)ᶜ from notMem_compl_iff.mpr hn) _).symm
  have he (n : ℕ) : (∫⁻ x, F n x ∂μ) = μ (A n)ᶜ :=
    lintegral_indicator_one (h n).compl
  simpa only [he,lintegral_zero] using hc

omit [IsProbabilityMeasure μ] in
theorem retain (ha : Tendsto (fun n ↦ μ (A n)ᶜ) atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ μ (B n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ (A n ∩ B n)ᶜ) atTop (𝓝 0) := by
  have h := ha.add hb
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le _) (fun n ↦ by rw [compl_inter]; exact measure_union_le _ _)

end Trimming

section Screen

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}

open LocalTest.Masked.FirstCut
variable {k d : ℕ} {a : Fin k} {f : (ℕ → A) → ℝ} {δ ε : ℝ}
    {I : Type*} [MeasurableSpace I] {c : Rates k}
    [Nonempty A] [StandardBorelSpace A]

abbrev Study (k : ℕ) (A Y : Type*) (n : ℕ) (I : Type*)
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace I] :=
  Survey k (ℕ → A) Y (Fin n → A) I

/-- The numerical bounds for a single word length. -/
structure Shapes (P : Study k A Y n I) (p : Measure A) [IsProbabilityMeasure p]
    (v : (ℕ → A) → Y) (a : Fin k) (f : (ℕ → A) → ℝ) (δ : ℝ) : Prop where
  prefix_eq : P.word = takeWord n
  exact : P.Accurate v a f δ
  geometry : P.Geometry v
  listed : P.Counted
  light : P.Light (iid p) v
  spread : P.Spread (iid p)

variable {P : Study k A Y n I}

def pass (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) (r : ℝ) (n : ℕ) :=
  {w | likelihood p v n w ≤ ENNReal.ofReal (exp (r*n))}

omit [Nonempty A] [StandardBorelSpace A] in
lemma pass_m (p : Measure A) [IsProbabilityMeasure p] (hv : Measurable v) (r : ℝ) (n : ℕ) :
    MeasurableSet (pass p v r n) := measurableSet_le (likelihood_m p hv n) measurable_const

def screen (p : Measure A) [IsProbabilityMeasure p] (hv : Measurable v) (r : ℝ)
    (P : Study k A Y n I) : Study k A Y n I :=
  {P with good := P.good ∩ pass p v r n, good_m := P.good_m.inter (pass_m p hv r n)}

/-- The grid, word and compatible region stay fixed. Only the good set shrinks. -/
theorem Shapes.ready [MeasurableEq I] (hv : Measurable v) (h : Shapes P p v a f δ)
    (hc : P.sizes = c.scales ε n) (ha : (iid p).map (pair v n) ≪ prior p v n) :
    (screen p hv (c.s+ε) P).Ready (iid p) v a f δ := by
  refine ⟨fun x hx ↦ h.exact x hx.1,?_,h.listed,fun x hx ↦ h.light x hx.1,?_,?_,?_⟩
  · exact ⟨h.geometry.diameter,fun x hx y hy ↦ h.geometry.model x hx.1 y hy.1,
      h.geometry.strip,h.geometry.volume,h.geometry.perturb⟩
  · filter_upwards [h.spread] with w hw
    intro y
    apply le_trans _ (hw y)
    exact measure_mono fun x hx ↦ ⟨hx.1.1,hx.2⟩
  · change (iid p).map (fun w ↦ (v w,P.word w)) ≪
      ((iid p).map v).prod ((iid p).map P.word)
    rw [h.prefix_eq]
    exact ha
  refine ae_of_all _ fun w hw ↦ ?_
  change ((iid p).map (fun w ↦ (v w,P.word w))).rnDeriv
    (((iid p).map v).prod ((iid p).map P.word)) (v w,P.word w) ≤ P.sizes.density
  rw [h.prefix_eq,hc]
  exact hw.2

end Screen

section Surveys

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}

open LocalTest.Masked.FirstCut
variable {k d : ℕ} {a : Fin k} {f : (ℕ → A) → ℝ} {δ ε : ℝ}
    {c : Rates k}
    [Nonempty A] [StandardBorelSpace A]
variable {I : ℕ → Type*} [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableEq (I n)]
    {N : ℕ → ℕ} [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] {m₀ : A → M}
    {U : A × Y → Y}
open LocalTest.Masked.CutRecovery LocalTest.Masked.Typical

def Surveys (I : ℕ → Type*) [∀ n, MeasurableSpace (I n)] (N : ℕ → ℕ)
    (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) (a : Fin k)
    (f : (ℕ → A) → ℝ) (c : Rates k) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∃ P : ∀ n, Study k A Y (N n) (I n),
      (∀ᶠ n in atTop, (P n).sizes = c.scales ε (N n) ∧ Shapes (P n) p v a f δ) ∧
      Tendsto (fun n ↦ iid p (P n).goodᶜ) atTop (𝓝 0)

theorem Surveys.tests (h : Surveys I N p v a f c)
    (hN : Tendsto N atTop atTop) (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal c.s) (hs : 0 ≤ c.s) :
    Tests (fun n ↦ Fin (N n) → A) I (iid p) v a f c := by
  intro δ hδ ε hε
  obtain ⟨P,hP,hg⟩ := h δ hδ ε hε
  obtain ⟨ha,hb⟩ := prefix_bound hv hU he hm hi hs (lt_add_of_pos_right _ hε)
  refine ⟨N,fun n ↦ screen p hv (c.s+ε) (P n),hN,?_,?_⟩
  · filter_upwards [hP] with n hn
    exact ⟨hn.1,hn.2.ready hv hn.1 (ha _)⟩
  have ht : Tendsto (fun n ↦ iid p (pass p v (c.s+ε) (N n))ᶜ) atTop (𝓝 0) := by
    refine discard (fun n ↦ pass_m p hv (c.s+ε) (N n)) ?_
    filter_upwards [hb] with w hw
    exact hN.eventually hw
  exact retain hg ht

def Graphs (I : ℕ → Type*) [∀ n, MeasurableSpace (I n)] (N : ℕ → ℕ)
    (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (F : (ℕ → A) → Frame d) (c : Rates k) :=
  ∀ i j : Fin d, k ≤ i.val → ∀ hj : j.val < k,
    Surveys I N p v ⟨j.val,hj⟩ (fun w ↦ proj (F w) k i j) c

theorem Graphs.across {F : (ℕ → A) → Frame d} (h : Graphs I N p v F c)
    (hN : Tendsto N atTop atTop) (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal c.s) (hs : 0 ≤ c.s) :
    Across (fun n ↦ Fin (N n) → A) I (iid p) v F c :=
  fun i j h₁ h₂ ↦ (h i j h₁ h₂).tests hN hv hU he hm hi hs

end Surveys

end Likelihood
end
