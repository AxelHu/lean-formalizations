import FirstCut.Models

/-! # The finite probability bound -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery

section Packet

open Module Matrix
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {k : ℕ} {Ω B W I : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W] [MeasurableSpace I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {j : Fin k}
    {d : Ω → ℝ} {δ : ℝ}

namespace Survey
variable (P : Survey k Ω B W I)

variable [StandardBorelSpace Ω] [Nonempty Ω]

def Counted : Prop :=
  ∀ a, ∃ A : Finset I, A.card ≤ P.sizes.count ∧
    ∀ z, (z,a) ∈ P.compatible → P.label z ∈ A

def Spread (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop :=
  ∀ᵐ a ∂μ.map P.word, ∀ y, posterior μ P.word id a
    {x ∈ P.good | P.input x ∈ ball y P.sizes.radius} ≤ P.sizes.small

def Light (μ : Measure Ω) (b : Ω → B) : Prop :=
  ∀ x ∈ P.good, μ (cell (P.label ∘ b) (P.label (b x))) ≤ P.sizes.light

def retained (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → B) :=
  P.good ∩ kept μ P.word (P.label ∘ b) P.sizes.heavy

def event (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → B) (j : Fin k) (δ : ℝ) :=
  P.test b j δ ∩ Prod.fst ⁻¹' kept μ P.word (P.label ∘ b) P.sizes.heavy

variable [StandardBorelSpace W] [MeasurableEq I]

theorem mass_left (hb : Measurable b) (ha : P.Accurate b j d δ) (hl : P.Counted) :
    μ (P.retained μ b)ᶜ ≤ μ P.goodᶜ + P.sizes.count * P.sizes.heavy⁻¹ := by
  let K := kept μ P.word (P.label ∘ b) P.sizes.heavy
  have sub : (P.retained μ b)ᶜ ⊆ P.goodᶜ ∪ P.good ∩ Kᶜ := by
    intro x hx
    by_cases hg : x ∈ P.good
    · exact .inr ⟨hg,fun h ↦ hx ⟨hg,h⟩⟩
    exact .inl hg
  apply (measure_mono sub).trans
  apply (measure_union_le _ _).trans
  apply add_le_add le_rfl
  apply discard P.word_m (P.label_m.comp hb) P.good_m
  intro a
  obtain ⟨A,hn,hh⟩ := hl a
  refine ⟨A,hn,?_⟩
  rintro x hx rfl
  exact hh _ (ha x hx).1

/-- Only cells which can contribute enter the list. This allows
arbitrarily heavy cells elsewhere in the distribution of the point. -/
theorem match_list (hb : Measurable b) (hδ : 0 < δ) (ha : P.Accurate b j d δ)
    (hg : P.Geometry b) (hL : P.Counted) (hf : P.Light μ b) (hs : P.Spread μ) :
    Patches μ P.word (P.label ∘ b) (P.event μ b j δ) P.sizes.count
      P.sizes.heavy (P.sizes.fee k δ) P.sizes.light := by
  classical
  intro z
  obtain ⟨A,hn,hh⟩ := hL z
  let D := fun i ↦ slice (P.event μ b j δ) (P.label ∘ b) z i
  refine ⟨A.filter (fun i ↦ (D i).Nonempty),
    le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hn,?_,?_⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨hh (b x) hx.1.2.1,x,hx,rfl⟩
  intro i hi
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hi).2
  have hi' : P.label (b x) = i := hx.2
  refine ⟨hi' ▸ hf x hx.1.1.1,?_⟩
  filter_upwards [hs,Typical.posterior_here μ P.word_m] with a he hw
  refine ⟨?_,?_⟩
  · apply le_trans _ (P.section_cost hb hδ ha hg hw he z i)
    exact measure_mono fun _ hy ↦ ⟨hy.1.1,hy.2⟩
  filter_upwards [hw] with y hy
  intro ht
  have hh' : 1 ≤ P.sizes.heavy * posterior μ P.word id (P.word y)
      (cell (P.label ∘ b) ((P.label ∘ b) y)) := ht.1.2
  rw [hy,ht.2] at hh'
  exact hh'

end Survey

end Packet

section FirstBound

open Module Matrix
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {k : ℕ} {Ω B W I : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W] [MeasurableSpace I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {j : Fin k}
    {d : Ω → ℝ} {δ : ℝ}

namespace Survey
variable (P : Survey k Ω B W I)

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable [StandardBorelSpace W] [MeasurableEq I]

/-- The sampled likelihood of a word and the point, relative to the
independent product. This is not a likelihood conditional on a grid. -/
def joint (μ : Measure Ω) (b : Ω → B) := μ.map (fun x ↦ (b x,P.word x))
def prior (μ : Measure Ω) (b : Ω → B) := (μ.map b).prod (μ.map P.word)

structure Ready (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → B)
    (j : Fin k) (d : Ω → ℝ) (δ : ℝ) : Prop where
  exact : P.Accurate b j d δ
  geometry : P.Geometry b
  listed : P.Counted
  light : P.Light μ b
  spread : P.Spread μ
  ac : P.joint μ b ≪ P.prior μ b
  likelihood : ∀ᵐ x ∂μ, x ∈ P.good →
    (P.joint μ b).rnDeriv (P.prior μ b) (b x,P.word x) ≤ P.sizes.density

/-- Finite-scale bound on the failure of a point to determine a graph entry.
The error for trimming small cells is paid outside the density factor. -/
theorem first_bound [StandardBorelSpace B] (hb : Measurable b) (hδ : 0 < δ)
    (h : P.Ready μ b j d δ) :
    redraw μ hb id {p | 3 * δ ≤ |d p.1 - d p.2|} ≤
      2 * (μ P.goodᶜ + P.sizes.count * P.sizes.heavy⁻¹) + P.sizes.bill k δ := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) P.word_m.aemeasurable
  have hk := kept_m (μ := μ) P.word_m (P.label_m.comp hb) P.sizes.heavy
  have ht : MeasurableSet (P.retained μ b) := P.good_m.inter hk
  have he : MeasurableSet (P.event μ b j δ) := (P.test_m hb _ _).inter (measurable_fst hk)
  have hc : Ceiling μ b P.word (P.retained μ b) (μ.map P.word) P.sizes.density := by
    refine ceiling_of_density hb P.word_m h.ac ?_
    filter_upwards [h.likelihood] with x hx
    exact fun ht ↦ hx ht.1
  have hm := P.mass_left (μ := μ) hb h.exact h.listed
  rw [two_mul]
  refine le_trans (difference hb P.word_m (P.label_m.comp hb) ht he hc
    (P.match_list hb hδ h.exact h.geometry h.listed h.light h.spread) ?_)
    (add_le_add (add_le_add hm hm) le_rfl)
  exact fun _ hx _ hy he' hh ↦ ⟨P.detect h.exact hx.1 hy.1 he' hh,hx.2⟩
end Survey

end FirstBound

section Centres

open Module Matrix
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {k : ℕ} {Ω B W I : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W] [MeasurableSpace I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {j : Fin k}
    {d : Ω → ℝ} {δ : ℝ}

namespace Survey
variable (P : Survey k Ω B W I)

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- One mass at the sampled point, before any restriction to good words. -/
def localMass (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω) :=
  posterior μ P.word id (P.word x)
    {y | dist (P.input y) (P.input x) < 2 * P.sizes.radius}

theorem localMass_m : Measurable (P.localMass μ) := by
  let A := {p : Ω × Ω | dist (P.input p.2) (P.input p.1) < 2 * P.sizes.radius}
  have h : MeasurableSet A := measurableSet_lt
    ((P.input_m.comp measurable_snd).dist (P.input_m.comp measurable_fst)) measurable_const
  exact Kernel.measurable_kernel_prodMk_left (κ := (posterior μ P.word id).comap P.word P.word_m) h

theorem spread_of_local [StandardBorelSpace W]
    (h : ∀ x ∈ P.good, P.localMass μ x ≤ P.sizes.small) : P.Spread μ := by
  filter_upwards [Typical.posterior_here μ P.word_m] with a ha
  intro z
  let S := {x ∈ P.good | P.input x ∈ ball z P.sizes.radius}
  by_cases hs : ∃ x ∈ S, P.word x = a
  · obtain ⟨x,hx,hw⟩ := hs
    have he := h x hx.1
    rw [localMass,hw] at he
    apply le_trans _ he
    apply measure_mono
    intro y hy
    change dist (P.input y) (P.input x) < 2 * _
    rw [two_mul]
    exact lt_of_le_of_lt (dist_triangle _ z _)
      (add_lt_add (mem_ball.mp hy.2) ((dist_comm _ _).trans_lt (mem_ball.mp hx.2)))
  rw [ae_iff] at ha
  apply le_trans _ (zero_le _)
  refine (measure_mono_null ?_ ha).le
  exact fun x hx hw ↦ hs ⟨x,hx,hw⟩
end Survey

end Centres

end LocalTest.Masked.FirstCut
end
