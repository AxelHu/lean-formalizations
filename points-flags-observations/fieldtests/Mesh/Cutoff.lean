import Mesh.Residual

/-! # Rereading with a single overflow symbol -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Mesh
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut

section Clip

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → Y} {f : Ξ × Y → Block d} {D a : ℝ}

open Likelihood
variable {W C : Type*} [Zero C] {w : Ω → W} {g : Ω → C} {K : Set Ω}
    {S : Set Ω} {l β : ℝ≥0∞}

def clipped (g : Ω → C) (K : Set Ω) (x : Ω) : Bool × C :=
  if x ∈ K then (true,g x) else (false,0)

lemma clipped_m [MeasurableSpace C] (hg : Measurable g) (hK : MeasurableSet K) :
    Measurable (clipped g K) := by
  exact Measurable.ite hK (measurable_const.prodMk hg) measurable_const

omit [IsProbabilityMeasure μ] in
lemma clipped_cells (hc : Cells μ g w S l β) (hK : MeasurableSet K) :
    Cells μ (clipped g K) w (S ∩ K) l β := by
  refine ⟨hc.measurable.inter hK,?_,?_⟩
  · intro a
    obtain ⟨R,hR,he⟩ := hc.list a
    refine ⟨R.image (Prod.mk true),(Nat.cast_le.mpr Finset.card_image_le).trans hR,?_⟩
    intro x hx ha
    rw [clipped,if_pos hx.2]
    exact Finset.mem_image_of_mem _ (he x hx.1 ha)
  intro x hx
  apply le_trans _ (hc.light x hx.1)
  apply measure_mono
  intro y hy
  change clipped g K y = clipped g K x at hy
  rw [clipped,clipped,if_pos hx.2] at hy
  split at hy
  · exact congrArg Prod.snd hy
  simp at hy

end Clip

section Overflow

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → Y} {f : Ξ × Y → Block d} {D a : ℝ}

open Likelihood LocalTest.Masked.CutRecovery
variable {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] [∀ n, StandardBorelSpace (W n)]
    [∀ n, Nonempty (W n)] {w : ∀ n, Ω → W n}
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [PseudoMetricSpace Y] [StandardBorelSpace Y] [Nonempty Y] {s : ℝ}

variable {K : ℕ → Set (Ξ × Y)}

def keptGrid (f : Ξ × Y → Block d) (t : ℝ) (K : ℕ → Set (Ξ × Y)) (n : ℕ) :=
  clipped (report f t n) (K n)

def truncated (ν : Measure Ξ) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b : Ω → Y) (w : ∀ n, Ω → W n) (f : Ξ × Y → Block d)
    (t : ℝ) (K : ℕ → Set (Ξ × Y)) (n : ℕ) :=
  remaining ν μ b (w n) (keptGrid f t K n)

theorem Patches.truncated_rate (H : Patches ν μ b f w c t)
    (hf : Measurable f) (hb : Measurable b) (hw : ∀ n, Measurable (w n))
    (hz : ∀ᵐ z ∂ν, ControlsDistance f z) (hl : ∀ᵐ x ∂μ, Lower μ b D x)
    (ht : 0 < t) (hs : 0 ≤ s)
    (hi : ∀ n, klDiv (μ.map (fun x ↦ (b x,w n x))) ((μ.map b).prod (μ.map (w n))) =
      n • ENNReal.ofReal s)
    (hk : ∀ n, MeasurableSet (K n))
    (hke : ∀ᵐ x ∂ν.prod μ, ∀ᶠ n in atTop, (x.1,b x.2) ∈ K n) :
    AtMost (truncated ν μ b w f t K) (s - available D t c) := by
  have hr (n : ℕ) : Measurable (keptGrid f t K n) :=
    clipped_m (report_m hf _ _) (hk n)
  have he := Likelihood.discard (μ := ν.prod μ)
    (fun n ↦ (observed hb) (hk n)) hke
  apply limit_bound
  · intro n
    have h := (reference_split ν hb (hw n) (hr n)).trans (hi n)
    apply ne_top_of_le_ne_top _ ((le_add_self).trans_eq h)
    rw [nsmul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  intro η hη
  obtain ⟨S,hS,hg⟩ := H.probabilities hf hb hz hl ht hη
  have hu := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  rw [ENNReal.toReal_zero] at hu
  have hlim := hS.add hu
  rw [zero_add] at hlim
  refine ⟨_,hlim,?_⟩
  filter_upwards [hg] with n hn
  let U := observation b ⁻¹' K n
  have hU : MeasurableSet U := observed hb (hk n)
  have hw' := excess_bill (ν := ν) (μ := μ) (s := s) (η := η) (a := available D t c)
    (t := payment c t) hb (hw n) (hr n) (hn.1.inter hU) (by
      filter_upwards [hn.2] with z h
      exact clipped_cells h ((measurable_const.prodMk measurable_id) hU)) (hi n) hs hη.le
  have hu' : (ν.prod μ).real (S n ∩ U)ᶜ ≤ (ν.prod μ).real (S n)ᶜ + (ν.prod μ).real Uᶜ := by
    rw [compl_inter]
    exact measureReal_union_le _ _
  exact hw'.2.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add hu' le_rfl)
      (abs_nonneg _))) le_rfl) (Nat.cast_nonneg _)) le_rfl)

end Overflow

end Mesh
end
