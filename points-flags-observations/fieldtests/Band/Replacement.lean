import Band.Terminal

/-! # Pair comparison and one prescribed row -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Band
open Paired Pullback Alignment Tempo
open scoped ComplexConjugate
universe u

section Kernels

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    {μ : Measure X} {p : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure p]
    {K : W → X → ℂ} {u r : ℝ} {b : W → ℂ}

variable {L : W → X → ℂ}

lemma Kernel.row (h : Kernel K) (w : W) : Integrable (K w) μ := by
  have hh := h.meas.comp
    (show Measurable fun x : X ↦ (w,x) from measurable_const.prodMk measurable_id)
  exact const_int hh (fun x ↦ (h.unit w x).le)

lemma Kernel.row_pair (h : Kernel K) (v : W × W) :
    Integrable (fun x ↦ corr K x v) μ :=
  (h.row v.1).mul_bdd
    (Complex.continuous_conj.measurable.comp
      (h.meas.comp (show Measurable fun x : X ↦ (v.2,x)
        from measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun x ↦ by
      change ‖conj (K v.2 x)‖ ≤ 1
      rw [Complex.norm_conj,h.unit])

lemma kernel_diff (a b c d : ℂ) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ‖a*conj b - c*conj d‖ ≤ ‖a-c‖+‖b-d‖ := by
  rw [show a*conj b - c*conj d = (a-c)*conj b + c*conj (b-d) by rw [map_sub]; ring]
  apply (norm_add_le ..).trans_eq
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,hb,hc,one_mul,mul_one]

lemma Kernel.compare_rows (hk : Kernel K) (hl : Kernel L) (μ : Measure X) [IsProbabilityMeasure μ]
    (v : W × W) :
    ‖∫ x, corr K x v ∂μ‖ ≤ ‖∫ x, corr L x v ∂μ‖ +
      ((∫ x, ‖K v.1 x-L v.1 x‖ ∂μ) + (∫ x, ‖K v.2 x-L v.2 x‖ ∂μ)) := by
  have hi (w) : Integrable (fun x ↦ ‖K w x-L w x‖) μ := ((hk.row w).sub (hl.row w)).norm
  apply (mean_cost (hk.row_pair v) (hl.row_pair v)).trans
  rw [← integral_add (hi _) (hi _)]
  apply add_le_add le_rfl
  exact integral_mono ((hk.row_pair v).sub (hl.row_pair v)).norm ((hi _).add (hi _))
    (fun x ↦ kernel_diff _ _ _ _ (hk.unit _ _) (hl.unit _ _))

end Kernels

section Replace

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    {μ : Measure X} {p : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure p]
    {K : W → X → ℂ} {u r : ℝ} {b : W → ℂ}

variable {L : W → X → ℂ} {U : Set X}

def price (K L : W → X → ℂ) (μ : Measure X) (w : W) :=
  ∫ x, ‖K w x - L w x‖ ∂μ

lemma Kernel.price_data (hk : Kernel K) (hl : Kernel L)
    (hh : ∀ᵐ x ∂μ, (∫ w, ‖K w x-L w x‖ ∂p) ≤ u) :
    Integrable (price K L μ) p ∧ (∫ w, price K L μ w ∂p) ≤ u := by
  let φ (w : W) (x : X) := ‖K w x-L w x‖
  have hi : Integrable (Function.uncurry φ) (p.prod μ) := by
    have h₁ : Integrable (Function.uncurry K) (p.prod μ) :=
      const_int hk.meas (fun _ ↦ (hk.unit _ _).le)
    have h₂ : Integrable (Function.uncurry L) (p.prod μ) :=
      const_int hl.meas (fun _ ↦ (hl.unit _ _).le)
    exact (h₁.sub h₂).norm
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).le.trans ?_⟩
  refine (integral_mono_ae hi.integral_prod_right (integrable_const u) hh).trans_eq ?_
  simp

lemma Kernel.replace (hk : Kernel K) (hl : Kernel L)
    (hh : ∀ᵐ x ∂μ, (∫ w, ‖K w x-L w x‖ ∂p) ≤ u) :
    pairSize p μ K ≤ pairSize p μ L + (u+u) := by
  obtain ⟨hi,hp⟩ := hk.price_data hl hh
  let f (v : W × W) := ‖∫ x, corr L x v ∂μ‖
  have hf : Integrable f (p.prod p) := hl.pair_int
  have hg := hi.comp_fst p
  have hj := hi.comp_snd p
  have h₁ : pairSize p μ K ≤
      ∫ v, f v + (price K L μ v.1 + price K L μ v.2) ∂p.prod p :=
    integral_mono hk.pair_int (hf.add (hg.add hj)) (hk.compare_rows hl μ)
  rw [integral_add hf (show Integrable
    (fun v : W × W ↦ price K L μ v.1 + price K L μ v.2) (p.prod p) from hg.add hj),
    integral_add hg hj,integral_fun_fst,integral_fun_snd,probReal_univ,one_smul] at h₁
  exact h₁.trans (add_le_add le_rfl (add_le_add hp hp))

lemma Kernel.row_cap (hk : Kernel K) (μ : Measure X) [IsProbabilityMeasure μ] (v : W × W) :
    ‖∫ x, corr K x v ∂μ‖ ≤ 1 := by
  apply norm_mean
  intro x
  rw [corr,norm_mul,Complex.norm_conj,hk.unit,hk.unit,one_mul]

lemma Kernel.rows (hk : Kernel K)
    (h : ∀ w, (∫ v, ‖∫ x, corr K x (w,v) ∂μ‖ ∂p) ≤ u) :
    pairSize p μ K ≤ u := by
  have hi : Integrable (fun v ↦ ‖∫ x, corr K x v ∂μ‖) (p.prod p) := hk.pair_int
  rw [pairSize,integral_prod _ hi]
  exact (integral_mono hi.integral_prod_left (integrable_const u) h).trans_eq (by simp)

end Replace

section Lines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b x y e : E} {h d s r : ℝ}

def reading (e x : E) := |inner ℝ e x|

lemma reading_symm (e x : E) : reading e x = reading x e := by
  rw [reading,reading,real_inner_comm]

lemma read_diff (he : ‖e‖ = 1) (x y : E) : reading e x - reading e y ≤ nearLine x y := by
  apply le_min
  · refine (abs_sub_abs_le_abs_sub ..).trans ?_
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm ..).trans_eq (by rw [he,one_mul])
  · have hu := abs_sub_abs_le_abs_sub (inner ℝ e x) (-inner ℝ e y)
    rw [abs_neg,sub_neg_eq_add,← inner_add_right] at hu
    exact hu.trans ((abs_real_inner_le_norm ..).trans_eq (by rw [he,one_mul]))

lemma read_perp (hx : ‖x‖ = 1) (ha : inner ℝ x a = 0) (b : E) :
    reading b x ≤ nearLine a b := by
  have hi := read_diff hx b a
  rw [show reading x a = 0 by rw [reading,ha,abs_zero],sub_zero,reading_symm,
    nearLine,norm_sub_rev,add_comm] at hi
  exact hi

lemma log_near (hd : 0 < d) (hx : d < s) (hy : d < r) (hu : s-r ≤ h) (hh : 0 < h) :
    Real.log s - Real.log r ≤ h/d := by
  rw [le_div_iff₀ hd]
  rcases le_total (Real.log s-Real.log r) 0 with h₀|h₀
  · exact (mul_nonpos_of_nonpos_of_nonneg h₀ hd.le).trans hh.le
  exact (mul_le_mul_of_nonneg_left hy.le h₀).trans
    ((diff_log (hd.trans hx) (hd.trans hy)).trans hu)

lemma log_readings (he : ‖e‖ = 1) (hd : 0 < d) (hx : d < reading e x) (hy : d < reading e y)
    (hh : 0 < h) (hu : nearLine x y ≤ h) :
    |Real.log (reading e x)-Real.log (reading e y)| ≤ h/d := by
  apply abs_sub_le_iff.mpr
  refine ⟨log_near hd hx hy ((read_diff he _ _).trans hu) hh,?_⟩
  rw [nearLine,norm_sub_rev,add_comm] at hu
  exact log_near hd hy hx ((read_diff he _ _).trans hu) hh

end Lines

section Row

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k j i : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {T : Endo E} {J C β u h η : ℝ}
    {ν : Measure E} [IsProbabilityMeasure ν]
variable [Nontrivial E] {F P H d a' b M : ℝ} {L A l : ℕ} {e v : E} {δ R U : ℝ}

def row (m : Paired.Action p μ z n) (e : E) (w : W) := axis (m.dual w e)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma row_unit (m : Paired.Action p μ z n) (he : ‖e‖ = 1) (w : W) : ‖row m e w‖ = 1 :=
  axis_unit (norm_pos_iff.mp (m.dual_log w he).1)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [Nontrivial E] in
lemma row_meas (hm : Measurable m.B) (e : E) : Measurable (row m e) := by
  letI := FiniteDimensional.proper ℝ E
  have hc : Continuous fun T : Endo E ↦ T e := by fun_prop
  have hv := hc.measurable.comp (dual_meas hm)
  exact hv.norm.inv.smul hv

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma fixed_row (m : Paired.Action p μ z n) (e x : E) (w : W) :
    ‖m.B w x‖ * reading e (ray m w x) =
    ‖m.dual w e‖ * reading (row m e w) x := by
  letI := FiniteDimensional.complete ℝ E
  have h₁ := congrArg (inner ℝ e) (scale_axis (m.B w x))
  have h₂ := congrArg (fun y ↦ inner ℝ y x) (scale_axis (m.dual w e))
  simp only [real_inner_smul_right] at h₁
  simp only [real_inner_smul_left] at h₂
  rw [reading,reading,ray,row,← abs_of_nonneg (norm_nonneg (m.B w x)),
    ← abs_of_nonneg (norm_nonneg (m.dual w e)),← abs_mul,← abs_mul,h₁,h₂]
  exact congrArg abs (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

end Row

end Band
end
