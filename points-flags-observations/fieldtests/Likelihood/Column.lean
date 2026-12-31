import Likelihood.Reference
import Likelihood.Exact

/-! # Quantitative column reading for the iid prefix -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Likelihood
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u

section Rotating

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ξ Ω B C W : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {w : Ω → W}
    {r : Ξ × Ω → C} {f : Ξ × B → C} {S : Set (Ξ × Ω)} {K β l : ℝ≥0∞}

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace B] [Nonempty B]
    [StandardBorelSpace C] {s η t : ℝ} {n : ℕ}

/-- Averaged single-scale inequality, even when the inverse flag has no atoms.
No measurable listing function in the reference or the prefix is needed. -/
theorem rotating_bound (hb : Measurable b) (hw : Measurable w) (hf : Measurable f)
    (hS : MeasurableSet S) (H : ∀ᵐ z ∂ν,
      Cells μ (fun x ↦ f (z,b x)) w (Prod.mk z ⁻¹' S)
        (mass ((t+η)*n)) (mass ((η-(s+t))*n)))
    (h : klDiv (μ.map (fun x ↦ (b x,w x))) ((μ.map b).prod (μ.map w)) =
      n • ENNReal.ofReal s)
    (hs : 0 ≤ s) (hη : 0 ≤ η) :
    remaining ν μ b w f ≠ ⊤ ∧
    (remaining ν μ b w f).toReal ≤
      ((ν.prod μ).real Sᶜ + exp (-η*n)) * s * n + 3 * η * n + log 2 := by
  letI := upgradeStandardBorel C
  let g := f ∘ observation (Ξ := Ξ) b
  have hg : Measurable g := hf.comp (observed hb)
  haveI := Measure.isProbabilityMeasure_map (μ := ν.prod μ) (marked_m hg).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hw.aemeasurable
  haveI : IsProbabilityMeasure ((ν.prod μ).map (fun x ↦ (marked g x,w x.2))) :=
    Measure.isProbabilityMeasure_map ((marked_m hg).prodMk (hw.comp measurable_snd)).aemeasurable
  have he := (reference_split ν hb hw hf).trans h
  constructor
  · apply ne_top_of_le_ne_top _ ((le_add_self).trans_eq he)
    rw [nsmul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hk := reference_prior (μ := μ) ν hg hw (mass ((t+2*η)*n)) (mass ((η-(s+t))*n))
  rw [mass_mul,show (t+2*η)*n + (η-(s+t))*n = -((s-3*η)*n) by ring] at hk
  have h' := leftover (covers_m hg) hs hη hk he
  have hu := reference_failure (μ := μ) hg hw hS H (mass ((t+2*η)*n))
    (by rw [cancel_list]; exact ENNReal.ofReal_ne_top)
  rw [cancel_list,show (mass (-η*n)).toReal = exp (-η*n) from
    ENNReal.toReal_ofReal (exp_pos _).le] at hu
  exact h'.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu hs) (Nat.cast_nonneg _)) le_rfl) le_rfl)

end Rotating

section Vanish

theorem vanish {u : ℕ → ℝ≥0∞} {s : ℝ}
    (H : ∀ η : ℝ, 0 < η → ∃ e : ℕ → ℝ,
      Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (u n).toReal ≤ (e n + exp (-η*n)) * s * n + 3 * η * n + log 2) :
    Tendsto (fun n ↦ (u n).toReal / n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a h ↦ Eventually.of_forall (fun n ↦ h.trans_le (by positivity)),?_⟩
  intro a ha
  let η := a / 6
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨e,he,hu⟩ := H η hη
  have hh := tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hη))
  have hx : Tendsto (fun n : ℕ ↦ log 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ ↦ (e n + exp (-η*n)) * s + 3 * η + log 2 / n)
      atTop (𝓝 (3 * η)) := by
    simpa only [Function.comp_def,zero_add,zero_mul,add_zero] using
      (((he.add hh).mul_const s).add_const (3 * η)).add hx
  have hlt : 3 * η < a := by unfold η; linarith
  filter_upwards [hu,hL.eventually (gt_mem_nhds hlt),eventually_gt_atTop 0] with n hn ht hp
  apply lt_of_le_of_lt _ ht
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),add_mul,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),add_mul]
  exact hn

end Vanish

section ColumnLimit

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {m₀ : A → M}

open LocalTest.Masked.FirstCut
variable {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {C : ℕ → Type*} [∀ n, MeasurableSpace (C n)] [∀ n, StandardBorelSpace (C n)]
    {f : ∀ n, Ξ × Y → C n}

/-- Conditional information of the actual prefix given a cell and an independent
reference. Widths may vary with the slack, reports may not. -/
theorem columnread (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal s) (hs : 0 ≤ s)
    (hf : ∀ n, Measurable (f n))
    (H : ∀ η : ℝ, 0 < η → ∃ (t : ℝ) (S : ℕ → Set (Ξ × (ℕ → A))),
      Tendsto (fun n ↦ (ν.prod (iid p)).real (S n)ᶜ) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, MeasurableSet (S n) ∧ ∀ᵐ z ∂ν,
        Cells (iid p) (fun w ↦ f n (z,v w)) (takeWord n) (Prod.mk z ⁻¹' S n)
          (mass ((t+η)*n)) (mass ((η-(s+t))*n))) :
    (∀ n, remaining ν (iid p) v (takeWord n) (f n) ≠ ⊤) ∧
    Tendsto (fun n ↦ (remaining ν (iid p) v (takeWord n) (f n)).toReal / n)
      atTop (𝓝 0) := by
  have hc (n : ℕ) : klDiv ((iid p).map (fun w ↦ (v w,takeWord n w)))
      (((iid p).map v).prod ((iid p).map (takeWord n))) = n • ENNReal.ofReal s := by
    have h := full_cost hL hv he hm n
    rw [hi] at h
    exact h
  constructor
  · intro n
    have h := (reference_split ν hv (measurable_takeWord n) (hf n)).trans (hc n)
    apply ne_top_of_le_ne_top _ ((le_add_self).trans_eq h)
    rw [nsmul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  apply vanish (s := s)
  intro η hη
  obtain ⟨t,S,hs',ht⟩ := H η hη
  refine ⟨_,hs',?_⟩
  filter_upwards [ht] with n hn
  exact (rotating_bound hv (measurable_takeWord n) (hf n) hn.1 hn.2 (hc n) hs hη.le).2

end ColumnLimit

end Likelihood
end
