import Paired.Endpoint

/-! # A fixed fraction detects a large dual coefficient -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Pullback
open Paired
universe u

section Sections

variable {W X : Type*} [MeasurableSpace W] [MeasurableSpace X]
    {p : Measure W} {μ : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure μ]

/-- The parameter event need not be known measurable. It is contained in a
level set of an integrable section mass. -/
theorem transfer {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {T : W × X → Y} (law : MeasurePreserving T (p.prod μ) ν)
    {S : Set Y} (hs : MeasurableSet S) {D : Set W} {c : ℝ} (hc : 0 < c)
    (h : ∀ w ∈ D, c ≤ μ.real {x | T (w,x) ∈ S}) :
    c * p.real D ≤ ν.real S := by
  let B := T ⁻¹' S
  have hb : MeasurableSet B := hs.preimage law.measurable
  let f : W × X → ℝ := B.indicator 1
  have hf : Integrable f (p.prod μ) := (integrable_const (1:ℝ)).indicator hb
  have nn : ∀ u, 0 ≤ f u := Set.indicator_nonneg (fun _ _ ↦ zero_le_one)
  let g (w : W) := ∫ x, f (w,x) ∂μ
  have he (w : W) : g w = μ.real {x | T (w,x) ∈ S} := by
    have hm : MeasurableSet {x | T (w,x) ∈ S} :=
      hb.preimage (measurable_const.prodMk measurable_id)
    rw [← integral_indicator_one hm]
    apply integral_congr_ae
    filter_upwards with x
    simp only [f,B,indicator,mem_preimage,mem_setOf_eq,Pi.one_apply]
  have hh := mul_meas_ge_le_integral_of_nonneg (f := g)
    (ae_of_all _ fun _ ↦ integral_nonneg (fun _ ↦ nn _)) hf.integral_prod_left c
  have hD : D ⊆ {w | c ≤ g w} :=
    fun w hw ↦ show c ≤ g w from (h w hw).trans_eq (he w).symm
  have h₀ : (∫ w, g w ∂p) = ν.real S := by
    rw [show (∫ w, g w ∂p) = ∫ u, f u ∂p.prod μ from (integral_prod f hf).symm,
      show f = B.indicator 1 from rfl, integral_indicator_one hb]
    exact law.measureReal_preimage hs.nullMeasurableSet
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hD) hc.le).trans (hh.trans_eq h₀)

/-- Remove the outer samples at which a product exceptional event
costs too much under the unrestricted inner law. -/
lemma thin (D : Set (W × X)) {c : ℝ} (hc : 0 < c) :
    c * p.real {w | c < μ.real {x | (w,x) ∈ D}} ≤ (p.prod μ).real D := by
  let ρ := p.prod μ
  have he : ρ.real (toMeasurable ρ D) = ρ.real D := by
    rw [Measure.real,measure_toMeasurable];rfl
  apply le_trans _ he.le
  refine transfer (MeasurePreserving.id ρ) (measurableSet_toMeasurable ρ D) hc ?_
  intro w hw
  exact (show c < μ.real {x | (w,x) ∈ D} from hw).le.trans
    (measureReal_mono fun _ hx ↦ subset_toMeasurable ρ D hx)

end Sections

section FixedMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E} {β K : ℝ}

def bound (μ : Measure X) (z n : X → E) (β K : ℝ) :=
  ∀ F : Paired.Field E, ‖F‖ = 1 → ∀ t : ℝ, 0 < t →
    μ.real {x | incidence F (z x) (n x) ≤ t} ≤ K*t^β

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma not_perp (h : bound μ z n β K) (hβ : 0 < β) (hk : 0 < K)
    (v : UnitProbe E) : ¬∀ᵐ x ∂μ, inner ℝ (n x) v.val = 0 := by
  intro he
  let d := 1/(2*K)
  have hd : 0 < d := by unfold d; positivity
  let F : Paired.Field E := (v.val,0)
  have hf : ‖F‖ = 1 := by simp [F,Prod.norm_def,v.property]
  have ht := Real.rpow_pos_of_pos hd β⁻¹
  have hh := h F hf _ ht
  have h₁ : ∀ᵐ x ∂μ, incidence F (z x) (n x) ≤ d^β⁻¹ := by
    filter_upwards [he] with x hx
    simpa [F,incidence,atPoint,hx] using ht.le
  have he' : {x | incidence F (z x) (n x) ≤ d^β⁻¹} =ᵐ[μ] Set.univ :=
    h₁.mono fun _ hx ↦ propext ⟨fun _ ↦ trivial,fun _ ↦ hx⟩
  rw [measureReal_def,measure_congr he',measure_univ,ENNReal.toReal_one,
    Real.rpow_inv_rpow hd.le hβ.ne'] at hh
  unfold d at hh
  rw [← mul_div_assoc] at hh
  have hu := (le_div_iff₀ (by positivity)).mp hh
  linarith

def reading (z n : X → E) (u : UnitProbe E × X) :=
  |inner ℝ (n u.2) u.1.val| / (1+‖z u.2‖)

variable [MeasurableSpace E] [BorelSpace E]

theorem fixed_mass (hz : Measurable z) (hn : Measurable n)
    (h : bound μ z n β K) (hβ : 0 < β) (hk : 0 < K) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ v : UnitProbe E,
      c ≤ μ.real {x | 2*d ≤ reading z n (v,x)} := by
  letI := FiniteDimensional.proper ℝ E
  letI : CompactSpace (UnitProbe E) := compact_probes
  letI : Nonempty (UnitProbe E) := have_probe
  have hm : Measurable (reading z n) := by
    have ht : Continuous (fun v : E × E ↦ |inner ℝ v.1 v.2|) := by fun_prop
    exact (ht.measurable.comp ((hn.comp measurable_snd).prodMk
      measurable_fst.subtype_coe)).div (measurable_const.add (hz.comp measurable_snd).norm)
  have hs (v : UnitProbe E) : ¬∀ᵐ x ∂μ, reading z n (v,x) = 0 := by
    intro hh
    apply not_perp h hβ hk v
    filter_upwards [hh] with x hx
    exact abs_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right
      (show (1:ℝ)+‖z x‖ ≠ 0 by positivity))
  obtain ⟨c,d,hc,_,hd,ht⟩ := positive_test hm (fun _ _ ↦
    div_nonneg (abs_nonneg _) (by positivity)) (fun x ↦ by
      exact (show Continuous (fun j : UnitProbe E ↦ |inner ℝ (n x) j.val|) by fun_prop).div_const (1+‖z x‖)) hs
  exact ⟨c,d,hc,hd,ht⟩

end FixedMass

end Pullback
end
