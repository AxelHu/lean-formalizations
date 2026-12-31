import Paired.Spanning
import Paired.Joint
import Mathlib.Analysis.MeanInequalitiesPow

/-! # The power bound under qualitative projective synchronization -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Coefficients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {X : Type*} [MeasurableSpace X] {W : Type u} [MeasurableSpace W]
    {p : Measure W} {μ : Measure X} {s a C : ℝ}
    {z n : X → E} {m : Action p μ z n}

def size (m : Action p μ z n) (w : W) := amount (m.A w) (m.B w) (m.trans w)

structure Coeff (m : Action p μ z n) (s : ℝ) : Prop where
  mA : Measurable m.A
  mB : Measurable m.B
  mt : Measurable m.trans
  moment : Integrable (fun w ↦ size m w ^ s) p

namespace Coeff
variable (h : Coeff m s)
include h

omit [BorelSpace E] in
lemma matrix (hs : 0 < s) : Integrable (fun w ↦ ‖m.A w‖^s) p := by
  refine h.moment.mono_nonneg (h.mA.norm.pow_const s).aestronglyMeasurable
    (ae_of_all _ fun w ↦ by positivity) (ae_of_all _ fun w ↦ ?_)
  apply Real.rpow_le_rpow (norm_nonneg _) _ hs.le
  unfold size amount
  linarith [norm_nonneg (m.B w),norm_nonneg (m.trans w)]

omit [BorelSpace (Endo E)] in
lemma shift (hs : 0 < s) : Integrable (fun w ↦ ‖m.trans w‖^s) p := by
  refine h.moment.mono_nonneg (h.mt.norm.pow_const s).aestronglyMeasurable
    (ae_of_all _ fun w ↦ by positivity) (ae_of_all _ fun w ↦ ?_)
  apply Real.rpow_le_rpow (norm_nonneg _) _ hs.le
  unfold size amount
  linarith [norm_nonneg (m.B w),norm_nonneg (m.A w)]

omit h [BorelSpace E] [MeasurableSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma one_step (m : Action p μ z n) (hs : 0 < s) (hu : s ≤ 1) (x : X) (w : W) :
    weight z s (m.step (w,x)) ≤ ‖m.trans w‖^s + ‖m.A w‖^s * weight z s x := by
  rw [weight,m.point,add_comm]
  apply (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le ..) hs.le).trans
  apply (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hs.le hu).trans
  refine add_le_add le_rfl ?_
  rw [weight,← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((m.A w).le_opNorm _) hs.le

lemma input (hs : 0 < s) (hu : s ≤ 1) (hz : Measurable z) (x : X) :
    Integrable (fun w ↦ weight z s (m.step (w,x))) p := by
  have hm : Measurable (fun w ↦ z (m.step (w,x))) :=
    hz.comp (m.law.measurable.comp (measurable_id.prodMk measurable_const))
  refine ((h.shift hs).add ((h.matrix hs).mul_const (weight z s x))).mono_nonneg
    (hm.norm.pow_const s).aestronglyMeasurable ?_ (ae_of_all _ (one_step m hs hu x))
  exact ae_of_all _ fun w ↦ Real.rpow_nonneg (norm_nonneg _) _

lemma mean (hs : 0 < s) (hu : s ≤ 1) (hz : Measurable z) (x : X) :
    (∫ w, weight z s (m.step (w,x)) ∂p) ≤
      (∫ w, ‖m.trans w‖^s ∂p) + (∫ w, ‖m.A w‖^s ∂p) * weight z s x := by
  have ht := h.shift hs
  have hi := (h.matrix hs).mul_const (weight z s x)
  rw [← integral_mul_const,← integral_add ht hi]
  exact integral_mono (h.input hs hu hz x) (ht.add hi) (one_step m hs hu x)

end Coeff

namespace Coeff

def motion (h : Coeff m s) (hs : 0 < s) (hu : s ≤ 1) (hz : Measurable z)
    (hA : (∫ w, ‖m.A w‖^s ∂p) ≤ a) (ht : (∫ w, ‖m.trans w‖^s ∂p) ≤ C) :
    Motion p μ (weight z s) a C where
  step := m.step
  law := m.law
  input := h.input hs hu hz
  drift x := (h.mean hs hu hz x).trans (add_le_add ht
    (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (norm_nonneg _) _)))

def affine (h : Coeff m s) (hs : 0 < s) (hu : s ≤ 1) (hz : Measurable z)
    (hA : (∫ w, ‖m.A w‖^s ∂p) ≤ a) (ht : (∫ w, ‖m.trans w‖^s ∂p) ≤ C) :
    Affine (h.motion hs hu hz hA ht) z n where
  A := m.A
  B := m.B
  trans := m.trans
  left := m.left
  mA := h.mA
  mB := h.mB
  mt := h.mt
  point := m.point
  normal := m.normal
  moment := ⟨s,hs,h.moment⟩

end Coeff

end Coefficients

section Translations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {X : Type*} [MeasurableSpace X] {W : Type u} [MeasurableSpace W]
    {p : Measure W} {μ : Measure X} {s a C : ℝ}
    {z n : X → E} {m : Action p μ z n}
 [IsProbabilityMeasure μ] [IsProbabilityMeasure p]

namespace Coeff

theorem stationary (h : Coeff m s) (hs : 0 < s) (hu : s ≤ 1) (hz : Measurable z)
    (hA : (∫ w, ‖m.A w‖^s ∂p) ≤ 1/2) : Integrable (weight z s) μ := by
  let C := ∫ w, ‖m.trans w‖^s ∂p
  have hc : 0 ≤ C := integral_nonneg (fun w ↦ Real.rpow_nonneg (norm_nonneg _) _)
  exact ((h.motion hs hu hz hA le_rfl).stationary_moment (by norm_num) hc
    (hz.norm.pow_const s) (fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)).1

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
lemma back (h : Coeff m s) (hs : 0 < s) (hu : s ≤ 1) (hz : Measurable z)
    (hA : (∫ w, ‖m.A w‖^s ∂p) ≤ 1/2) (x : X) :
    (∫ w, ‖m.trans w‖^s ∂p) ≤
      (∫ w, weight z s (m.step (w,x)) ∂p) + weight z s x := by
  have ht := (h.matrix hs).mul_const (weight z s x)
  have hx := h.input hs hu hz x
  have hg : (∫ w, ‖m.A w‖^s ∂p) * weight z s x ≤ weight z s x :=
    mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (hA.trans (by norm_num))
  refine le_trans ?_ (add_le_add le_rfl hg)
  rw [← integral_mul_const,← integral_add hx ht]
  apply integral_mono (h.shift hs) (hx.add ht)
  intro w
  have he : m.trans w = z (m.step (w,x)) - m.A w (z x) := by
    rw [m.point,add_sub_cancel_left]
  simp only [Pi.add_apply]
  rw [he]
  apply (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le ..) hs.le).trans
  apply (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hs.le hu).trans
  refine add_le_add le_rfl ?_
  rw [weight,← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((m.A w).le_opNorm _) hs.le

/-- Uniformity in the block length is a consequence. No maximal
inequality for translation parts is needed. -/
theorem uniform_shift (h : Coeff m s) (hs : 0 < s) (hu : s ≤ 1) (hz : Measurable z)
    (hA : (∫ w, ‖m.A w‖^s ∂p) ≤ 1/2) :
    (∫ w, ‖m.trans w‖^s ∂p) ≤ (∫ x, weight z s x ∂μ) + (∫ x, weight z s x ∂μ) := by
  have hi := h.stationary hs hu hz hA
  have ht := (m.law.integrable_comp_of_integrable hi).integral_prod_right
  have hh := integral_mono (μ := μ) (integrable_const _) (ht.add hi) (h.back hs hu hz hA)
  simp only [Pi.add_apply] at hh
  rwa [integral_const,probReal_univ,one_smul,integral_add ht hi,read_stationary m.law hi] at hh

end Coeff

end Translations

section BlockTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E} {s a C : ℝ}
    {ι : Type*} {W : ι → Type u} [∀ i, MeasurableSpace (W i)]
    {p : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (p i)]

def incidences (μ : Measure X) (z n : X → E) : Prop :=
  ∃ β K : ℝ, 0 < β ∧ 0 < K ∧ ∀ F : Field E, ‖F‖ = 1 → ∀ t : ℝ, 0 < t →
    μ.real {x | incidence F (z x) (n x) ≤ t} ≤ K * t^β

def discrepancy {U : Type*} [MeasurableSpace U] {ρ : Measure U}
    (m : Action ρ μ z n) (δ : ℝ) (x : X) :=
  {u : U × X | δ < nearLine (n (m.step u)) (n (m.step (u.1,x)))}

def Sync (p : ∀ i, Measure (W i)) (μ : Measure X) (z n : X → E) (s : ℝ) :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε →
    ∃ i, ∃ m : Action (p i) μ z n, Coeff m s ∧
      (∫ w, ‖m.A w‖^s ∂p i) ≤ ε ∧
      ∀ x, ((p i).prod μ).real (discrepancy m δ x) ≤ ε

lemma markov_power {U : Type*} [MeasurableSpace U] {ρ : Measure U} [IsFiniteMeasure ρ]
    {f : U → ℝ} {δ ε : ℝ} (hn : ∀ x, 0 ≤ f x)
    (hs : 0 < s) (hd : 0 < δ) (hi : Integrable (fun x ↦ f x ^ s) ρ)
    (h : (∫ x, f x ^ s ∂ρ) ≤ δ^s * ε) :
    ρ.real {x | δ < f x} ≤ ε := by
  have hp (x) : 0 ≤ f x ^ s := Real.rpow_nonneg (hn _) _
  have hh := mul_meas_ge_le_integral_of_nonneg (ae_of_all ρ hp) hi (δ^s)
  apply le_trans _ (le_of_mul_le_mul_left (hh.trans h) (Real.rpow_pos_of_pos hd _))
  exact measureReal_mono fun x (hx : δ < f x) ↦ show δ^s ≤ f x ^ s from
    Real.rpow_le_rpow hd.le hx.le hs.le

theorem normal_of_sync (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hs : 0 < s) (hs' : s ≤ 1)
    (span : ∀ F, (∀ᵐ x ∂μ, incidence F (z x) (n x) = 0) → F = 0)
    (hb : Sync p μ z n s) : incidences μ z n := by
  let I := ∫ x, weight z s x ∂μ
  have hnn : 0 ≤ I := integral_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  apply normal (p := p) hz hn hu hs (show (1:ℝ)/2 < 1 by norm_num) (add_nonneg hnn hnn) span
  intro δ ε hd he
  obtain ⟨i,m,h,hi,ht⟩ := hb δ (min (1/2) (min (δ^s * ε) ε)) hd (by positivity)
  have hm := hi.trans (min_le_left ..)
  have hh := hi.trans (min_le_right ..)
  have ht' := h.uniform_shift hs hs' hz hm
  refine ⟨i,h.motion hs hs' hz hm ht',h.affine hs hs' hz hm ht',?_,?_⟩
  · exact markov_power (fun w ↦ norm_nonneg (m.A w)) hs hd (h.matrix hs)
      (hh.trans (min_le_left ..))
  · exact fun x ↦ (ht x).trans ((min_le_right ..).trans (min_le_right ..))

/-- The single-letter action is used only for spanning. Long blocks
need only a small matrix moment and qualitative synchronization. -/
theorem normal_fields {U J : Type*} [MeasurableSpace U] {ρ : Measure U}
    [Fintype J] [DecidableEq J] {e : Module.Basis J ℝ E}
    (m : Action ρ μ z n) (hf : full e ρ m.A)
    (hnf : ∀ c, ¬∀ᵐ w ∂ρ, m.A w c+m.trans w = c)
    (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hs : 0 < s) (hs' : s ≤ 1) (hb : Sync p μ z n s) :
    incidences μ z n := normal_of_sync hz hn hu hs hs' (m.span hu hf hnf) hb

end BlockTest

end Paired
end
