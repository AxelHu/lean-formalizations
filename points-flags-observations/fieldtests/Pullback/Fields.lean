import Pullback.Family

/-! # Transfer to the entire affine field, its value and fixed vectors -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Pullback
open Paired
universe u

section Identity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E} {β K : ℝ}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    {F : Paired.Field E} {d t : ℝ}

def pull (m : Paired.Action p μ z n) (w : W) (F : Paired.Field E) :=
  pullField (m.A w) (m.B w) (m.trans w) F

omit [IsProbabilityMeasure μ] in
lemma inverse_positive (m : Paired.Action p μ z n) (w : W) : 0 < ‖m.B w‖ := by
  apply norm_pos_iff.mpr
  intro h
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  exact hv (by simpa [h] using (m.left w v).symm)

omit [IsProbabilityMeasure μ] [Nontrivial E] in
lemma factor (m : Paired.Action p μ z n) (hu : ∀ x, ‖n x‖ = 1)
    (F : Paired.Field E) (w : W) (x : X) :
    incidence (pull m w F) (z x) (n x) =
      ‖m.dual w (n x)‖ * incidence F (z (m.step (w,x))) (n (m.step (w,x))) := by
  obtain ⟨u,he⟩ := m.normal w x
  rw [incidence,pull,atPoint_pull,← ContinuousLinearMap.adjoint_inner_left,he,
    real_inner_smul_left,abs_mul,Paired.Action.dual,he,norm_smul,hu,mul_one,Real.norm_eq_abs,
    incidence,m.point]

omit [IsProbabilityMeasure μ] in
lemma good_read (m : Paired.Action p μ z n) (hu : ∀ x, ‖n x‖ = 1)
    (hd : 0 < d) {w : W} (h : ‖pull m w F‖ ≤ t * ‖m.B w‖) {x : X}
    (hx : d * ‖m.B w‖ * (1+‖z x‖) ≤ ‖m.dual w (n x)‖) :
    incidence F (z (m.step (w,x))) (n (m.step (w,x))) ≤ t/d := by
  have hb := inverse_positive m w
  have hz : 0 < 1 + ‖z x‖ := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hd hb) hz)
  calc
    _ ≤ ‖m.dual w (n x)‖ * incidence F (z (m.step (w,x))) (n (m.step (w,x))) :=
      mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _ = _ := (factor m hu F w x).symm
    _ ≤ ‖n x‖ * ‖atPoint (pull m w F) (z x)‖ := abs_real_inner_le_norm _ _
    _ ≤ (1+‖z x‖)*(t*‖m.B w‖) := by
      rw [hu,one_mul]
      exact (atPoint_norm ..).trans (mul_le_mul_of_nonneg_left h hz.le)
    _ = _ := by field_simp

end Identity

section LargeDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E} {β K : ℝ} {d : ℝ}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma large_image {B : Endo E} (hB : 0 < ‖B‖) :
    ∃ y : E, ‖y‖ = 1 ∧ ‖B‖/2 < ‖B y‖ := by
  by_contra! hh
  have h₀ := ContinuousLinearMap.opNorm_le_of_unit_norm (f := B) (by positivity) hh
  linarith

omit [Nontrivial E] [MeasurableSpace X] in
/-- The good direction can be chosen separately for each matrix. -/
lemma large_dual {B : Endo E} (hB : 0 < ‖B‖) (hd : 0 < d) :
    ∃ v : UnitProbe E, ∀ x, 2*d ≤ reading z n (v,x) →
      d * ‖B‖ * (1+‖z x‖) ≤ ‖ContinuousLinearMap.adjoint B (n x)‖ := by
  obtain ⟨y,hy,h⟩ := large_image hB
  have hp : 0 < ‖B y‖ := (half_pos hB).trans h
  let v := unit (B y) (norm_pos_iff.mp hp)
  refine ⟨v,?_⟩
  intro x hx
  change 2*d ≤ |inner ℝ (n x) v.val|/(1+‖z x‖) at hx
  have he := (le_div_iff₀ (by positivity)).mp hx
  have hk : ‖B y‖ • v.val = B y := by
    simp [v,unit,smul_smul,hp.ne']
  calc
    _ = ‖B‖/2 * (2*d*(1+‖z x‖)) := by ring
    _ ≤ ‖B y‖ * |inner ℝ (n x) v.val| := mul_le_mul h.le he (by positivity) hp.le
    _ = |inner ℝ (n x) (B y)| := by
      have hh := congrArg (fun u ↦ |inner ℝ (n x) u|) hk
      simpa only [real_inner_smul_right,abs_mul,abs_of_nonneg hp.le] using hh
    _ ≤ _ := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      simpa only [hy,mul_one] using abs_real_inner_le_norm (ContinuousLinearMap.adjoint B (n x)) y

end LargeDual

section FieldLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E} {β K : ℝ}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    {F : Paired.Field E} {d t : ℝ}
    [MeasurableSpace E] [BorelSpace E]

theorem pull_units (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (h : bound μ z n β K) (hβ : 0 < β) (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Type u) [MeasurableSpace W] (p : Measure W)
      [IsProbabilityMeasure p] (m : Paired.Action p μ z n) (F : Paired.Field E),
      ‖F‖ = 1 → ∀ t : ℝ, 0 < t →
      p.real {w | ‖pull m w F‖ ≤ t * ‖m.B w‖} ≤ C*t^β := by
  letI := FiniteDimensional.proper ℝ E
  obtain ⟨c,d,hc,hd,hm⟩ := fixed_mass hz hn h hβ hk
  refine ⟨K/d^β/c,by positivity,?_⟩
  intro W _ p _ m F hF t ht
  let S := {x | incidence F (z x) (n x) ≤ t/d}
  have hs : MeasurableSet S := by
    have hj : Continuous (fun y : E × E ↦ incidence F y.1 y.2) :=
      incidence_cont.comp (continuous_const.prodMk continuous_id)
    exact measurableSet_le (hj.measurable.comp (hz.prodMk hn)) measurable_const
  let D := {w | ‖pull m w F‖ ≤ t * ‖m.B w‖}
  have hh (w) (hw : w ∈ D) : c ≤ μ.real {x | m.step (w,x) ∈ S} := by
    obtain ⟨v,hv⟩ := large_dual (n := n) (z := z) (inverse_positive m w) hd
    apply (hm v).trans
    exact measureReal_mono fun x hx ↦ good_read m hu hd hw (hv x hx)
  apply le_of_mul_le_mul_left _ hc
  refine ((transfer m.law hs hc hh).trans (h F hF _ (div_pos ht hd))).trans_eq ?_
  rw [Real.div_rpow ht.le hd.le]
  field_simp

def law (μ : Measure X) (z n : X → E) (β C : ℝ) :=
  ∀ (W : Type u) [MeasurableSpace W] (p : Measure W)
    [IsProbabilityMeasure p] (m : Paired.Action p μ z n) (F : Paired.Field E),
    F ≠ 0 → ∀ t : ℝ, 0 < t →
    p.real {w | ‖pull m w F‖ ≤ t * ‖m.B w‖ * ‖F‖} ≤ C*t^β

theorem pull_law (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (h : bound μ z n β K) (hβ : 0 < β) (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ law.{u} μ z n β C := by
  obtain ⟨C,hc,hh⟩ := pull_units.{u} hz hn hu h hβ hk
  refine ⟨C,hc,?_⟩
  intro W _ p _ m F hF t ht
  let j := unit F hF
  apply le_trans _ (hh W p m j.val j.property t ht)
  refine measureReal_mono ?_
  intro w hw
  change ‖pull m w F‖ ≤ t*‖m.B w‖*‖F‖ at hw
  change ‖onFields (m.A w) (m.B w) (m.trans w) (‖F‖⁻¹ • F)‖ ≤ t*‖m.B w‖
  have hp := norm_pos_iff.mpr hF
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,div_le_iff₀ hp]
  exact hw

end FieldLaw

section Initial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E} {β K : ℝ}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    {F : Paired.Field E} {d t : ℝ} {C : ℝ}
    [IsProbabilityMeasure p]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [Nontrivial E] in
/-- If the linear part is small, the constant part alone records
the size of the pulled field up to the given scale. -/
lemma shift_inclusion (m : Paired.Action p μ z n) (F : Paired.Field E) (t : ℝ) :
    {w | ‖m.B w (atPoint F (m.trans w))‖ ≤ t * ‖m.B w‖ * ‖F‖} ⊆
      {w | ‖pull m w F‖ ≤ t * ‖m.B w‖ * ‖F‖} ∪ {w | t < ‖m.A w‖} := by
  intro w hw
  by_cases ht : t < ‖m.A w‖
  · exact Or.inr ht
  left
  change ‖pull m w F‖ ≤ _
  rw [pull,pullField,Prod.norm_def]
  apply max_le hw
  calc
    _ ≤ ‖m.B w‖ * ‖F.2.comp (m.A w)‖ := (m.B w).opNorm_comp_le _
    _ ≤ ‖m.B w‖ * (‖F.2‖*‖m.A w‖) :=
      mul_le_mul_of_nonneg_left (F.2.opNorm_comp_le _) (norm_nonneg _)
    _ ≤ ‖m.B w‖ * (‖F‖*t) := mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_snd_le _) (not_lt.mp ht) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)
    _ = _ := by ring

omit [IsProbabilityMeasure μ] [Nontrivial E] in
theorem shift_tail (hl : law.{u} μ z n β C) (m : Paired.Action p μ z n)
    (hF : F ≠ 0) (ht : 0 < t) :
    p.real {w | ‖m.B w (atPoint F (m.trans w))‖ ≤ t*‖m.B w‖*‖F‖} ≤
      C*t^β + p.real {w | t < ‖m.A w‖} :=
  (measureReal_mono (shift_inclusion m F t)).trans ((measureReal_union_le _ _).trans
    (add_le_add (hl W p m F hF t ht) le_rfl))

omit [IsProbabilityMeasure μ] [Nontrivial E] in
theorem shift_absolute (hl : law.{u} μ z n β C) (m : Paired.Action p μ z n)
    (hF : F ≠ 0) (ht : 0 < t) {r : ℝ} (hr : r ≤ t*‖F‖) :
    p.real {w | ‖m.B w (atPoint F (m.trans w))‖ ≤ r*‖m.B w‖} ≤
      C*t^β + p.real {w | t < ‖m.A w‖} := by
  apply le_trans _ (shift_tail hl m hF ht)
  refine measureReal_mono ?_
  intro w hw
  exact le_trans (show ‖m.B w (atPoint F (m.trans w))‖ ≤ r*‖m.B w‖ from hw)
    ((mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans_eq (by ring))

end Initial

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E} {β K : ℝ}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    {F : Paired.Field E} {d t : ℝ} {C : ℝ}
    [IsProbabilityMeasure p]

omit [IsProbabilityMeasure μ] [Nontrivial E] in
theorem vector_tail (hl : law.{u} μ z n β C) (m : Paired.Action p μ z n)
    {v : E} (hv : v ≠ 0) (ht : 0 < t) :
    p.real {w | ‖m.B w v‖ ≤ t*‖m.B w‖*‖v‖} ≤ C*t^β := by
  have hf : ((v,0) : Paired.Field E) ≠ 0 := fun h ↦ hv (congrArg Prod.fst h)
  have hn (v : E) : ‖((v,0) : Paired.Field E)‖ = ‖v‖ := by
    simp [Prod.norm_def]
  have he (w) : pull m w (v,0) = (m.B w v,0) := by
    simp [pull,pullField,atPoint]
  simpa only [he,hn] using hl W p m (v,0) hf t ht

end Vector

end Pullback
end
