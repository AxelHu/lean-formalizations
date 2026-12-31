import Band.Replacement
import Band.Frequency

/-! # The unweighted estimate from quotients of linear forms -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Band
open Paired Pullback Alignment Tempo
open scoped ComplexConjugate
universe u

section Ratio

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

def linearPhase (t : ℝ) (a x : E) := wave t (Real.log (reading a x))

def quotient (ν : Measure E) (t : ℝ) (a b : E) :=
  ‖∫ x, linearPhase t a x * conj (linearPhase t b x) ∂ν‖

def Offset (m : Paired.Action p μ z n) (e : E) (w : W) :=
  Real.log ‖m.dual w e‖ - Real.log (reading e (ray m w e))

def proxy (m : Paired.Action p μ z n) (e : E) (t : ℝ) (w : W) (x : E) :=
  wave t (Offset m e w) * linearPhase t (row m e w) x

omit [Nontrivial E] [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
lemma proxy_kernel (hm : Measurable m.B) (e : E) (t : ℝ) : Kernel (proxy m e t) := by
  letI := FiniteDimensional.proper ℝ E
  have hh : Continuous (fun v : E × E ↦ reading v.1 v.2) := by unfold reading; fun_prop
  have hr : Measurable fun w ↦ reading e (ray m w e) :=
    hh.measurable.comp (measurable_const.prodMk (ray_meas hm e))
  have hc : Continuous (fun T : Endo E ↦ T e) := by fun_prop
  have ho : Measurable (Offset m e) :=
    (hc.measurable.comp (dual_meas hm)).norm.log.sub hr.log
  have hl : Measurable fun u : W × E ↦ reading (row m e u.1) u.2 :=
    hh.measurable.comp (((row_meas hm e).comp measurable_fst).prodMk measurable_snd)
  refine ⟨((wave_meas t ho).comp measurable_fst).mul (wave_meas t hl.log),?_⟩
  intro w x
  rw [proxy,norm_mul,linearPhase,wave_unit,wave_unit,one_mul]

omit [Nontrivial E] [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [IsProbabilityMeasure ν]
    [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma cancel_offset (m : Paired.Action p μ z n) (t : ℝ) (e : E) (w v : W) :
    ‖∫ x, corr (proxy m e t) x (w,v) ∂ν‖ =
      quotient ν t (row m e w) (row m e v) := by
  let a := wave t (Offset m e w) * conj (wave t (Offset m e v))
  let f (x : E) := linearPhase t (row m e w) x * conj (linearPhase t (row m e v) x)
  have he : (∫ x, corr (proxy m e t) x (w,v) ∂ν) = a * (∫ x, f x ∂ν) := by
    refine Eq.trans ?_ (integral_const_mul (μ := ν) a f)
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [corr,proxy,a,f,map_mul]
    ring
  rw [he,norm_mul,show ‖a‖ = 1 by unfold a; rw [norm_mul,Complex.norm_conj,wave_unit,wave_unit,one_mul],
    one_mul]
  rfl

end Ratio

section Offset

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

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma exact_row (m : Paired.Action p μ z n) (he : ‖e‖ = 1) (hx : x ≠ 0) (w : W)
    (hh : 0 < reading e (ray m w x)) :
    Real.log ‖m.B w x‖ + Real.log (reading e (ray m w x)) =
      Real.log ‖m.dual w e‖ + Real.log (reading (row m e w) x) := by
  have h₁ := norm_pos_iff.mpr (image_ne m w hx)
  have h₂ := (m.dual_log w he).1
  have h₃ : 0 < ‖m.dual w e‖ * reading (row m e w) x := by
    rw [← fixed_row]
    exact mul_pos h₁ hh
  rw [← Real.log_mul h₁.ne' hh.ne',fixed_row,
    Real.log_mul h₂.ne' (pos_of_mul_pos_right h₃ h₂.le).ne']

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma replace_point (m : Paired.Action p μ z n) (he : ‖e‖ = 1) (hx : x ≠ 0) (w : W)
    (t : ℝ) (hδ : 0 < δ) (hh : 0 < h)
    (h₁ : δ < reading e (ray m w x)) (h₂ : δ < reading e (ray m w e))
    (h₃ : nearLine (ray m w x) (ray m w e) ≤ h) :
    ‖unmarked m t w x - proxy m e t w x‖ ≤ 2*|t| * (h/δ) := by
  have hu := exact_row m he hx w (hδ.trans h₁)
  have hv := log_readings he hδ h₁ h₂ hh h₃
  rw [proxy,linearPhase,← wave_add]
  change ‖wave t (Real.log ‖m.B w x‖) - _‖ ≤ _
  apply (wave_lip ..).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Offset,show Real.log ‖m.B w x‖ - (Real.log ‖m.dual w e‖ -
    Real.log (reading e (ray m w e)) + Real.log (reading (row m e w) x)) =
      Real.log (reading e (ray m w e)) - Real.log (reading e (ray m w x)) by linarith only [hu],
    abs_sub_comm]
  exact hv

end Offset

section Separate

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

def Strip (m : Paired.Action p μ z n) (e : E) (δ D : ℝ) :=
  ∀ x, ‖x‖ = 1 → p.real {w | reading e (ray m w x) ≤ δ} ≤ D

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma row_op (m : Paired.Action p μ z n) (he : ‖e‖ = 1) (w : W) :
    ‖m.dual w e‖ ≤ ‖m.B w‖ := by
  letI := FiniteDimensional.complete ℝ E
  have h := (ContinuousLinearMap.adjoint (m.B w)).le_opNorm e
  rw [he,mul_one,ContinuousLinearMap.adjoint.norm_map] at h
  exact h

omit [IsProbabilityMeasure μ] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma far_row (hl : law.{u} μ z n β C)
    (hd : 1 < Module.finrank ℝ E) (he : ‖e‖ = 1)
    (hu : Strip m e δ D) (hδ : 0 < δ) (y : E) :
    p.real {w | nearLine y (row m e w) ≤ δ^2} ≤ C*δ^β + D := by
  obtain ⟨x,hx,hp⟩ := normal_choice (fun _ : Fin 1 ↦ y) hd
  have hz := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hk := vector_tail hl m hz hδ
  simp only [hx,mul_one] at hk
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans (add_le_add hk (hu x hx)))
  intro w hw
  by_contra hh
  have h₁ : δ*‖m.B w‖ < ‖m.B w x‖ := lt_of_not_ge (fun h ↦ hh (Or.inl h))
  have h₂ : δ < reading e (ray m w x) := lt_of_not_ge (fun h ↦ hh (Or.inr h))
  have h₃ : reading (row m e w) x ≤ δ^2 := (read_perp hx (hp 0) _).trans hw
  have h₄ := mul_le_mul (row_op m he w) h₃
    (abs_nonneg _) (norm_nonneg _)
  rw [← fixed_row] at h₄
  have h₅ := mul_lt_mul_of_pos_right h₁ hδ
  have h₆ := mul_lt_mul_of_pos_left h₂ ((mul_nonneg hδ.le (norm_nonneg _)).trans_lt h₁)
  linarith only [h₄,h₅,h₆]

end Separate

section Use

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

def RatioAt (ν : Measure E) (t δ b : ℝ) :=
  ∀ a c : E, ‖a‖ = 1 → ‖c‖ = 1 → δ^2 < nearLine a c → quotient ν t a c ≤ b

def Ratios (ν : Measure E) (F P : ℝ) :=
  ∃ δ b : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < b ∧ b < 1 ∧
    ∀ᶠ i : ℕ in atTop, ∀ t : ℝ, F^i ≤ |t| → |t| ≤ P^i → RatioAt ν t (δ^i) (b^i)

omit [IsProbabilityMeasure μ] [Nontrivial E] in
lemma rows_bound (hm : Measurable m.B) (hl : law.{u} μ z n β C)
    (hd : 1 < Module.finrank ℝ E) (he : ‖e‖ = 1)
    (hu : Strip m e δ D) (hδ : 0 < δ) (hb : 0 ≤ b) (h : RatioAt ν t δ b) :
    pairSize p ν (proxy m e t) ≤ b + (C*δ^β+D) := by
  have hk := proxy_kernel hm e t
  refine hk.rows (fun w ↦ ?_)
  rw [← one_mul (C*δ^β+D)]
  apply discard hb one_pos.le (far_row hl hd he hu hδ (row m e w))
    (fun v ↦ hk.row_cap ν (w,v))
  intro v hv
  rw [cancel_offset]
  exact h _ _ (row_unit m he _) (row_unit m he _) (lt_of_not_ge hv)

omit [IsProbabilityMeasure μ] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma replace_row (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hu : Strip m e δ D) (hg : Synced m h U)
    (hδ : 0 < δ) (hh : 0 < h) (t : ℝ) :
    (∫ w, ‖unmarked m t w x - proxy m e t w x‖ ∂p) ≤
      2*|t| * (h/δ) + 2*(D+D+U) := by
  have hx' := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have he' := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hc := (measureReal_union_le ..).trans (add_le_add
    ((measureReal_union_le ..).trans (add_le_add (hu x hx) (hu e he))) (hg x e hx' he'))
  refine discard (by positivity) two_pos.le hc ?_ ?_
  · intro w
    apply (norm_sub_le ..).trans
    rw [unmarked,phase_unit,proxy,linearPhase,norm_mul,wave_unit,wave_unit,one_mul]
    norm_num
  intro w hw
  exact replace_point m he hx' w t hδ hh
    (lt_of_not_ge fun h ↦ hw (Or.inl (Or.inl h)))
    (lt_of_not_ge fun h ↦ hw (Or.inl (Or.inr h)))
    (le_of_not_gt fun h ↦ hw (Or.inr h))

omit [IsProbabilityMeasure μ] [Nontrivial E] in
theorem from_rows (hm : Measurable m.B) (hl : law.{u} μ z n β C)
    (hd : 1 < Module.finrank ℝ E) (he : ‖e‖ = 1)
    (hu : Strip m e δ D) (hg : Synced m h U) (hδ : 0 < δ) (hh : 0 < h)
    (hn : ∀ᵐ x ∂ν, ‖x‖ = 1) (hb : 0 ≤ b) (hr : RatioAt ν t δ b) :
    pairSize p ν (unmarked m t) ≤ b + (C*δ^β+D) +
      2*(2*|t| * (h/δ) + 2*(D+D+U)) := by
  have hk : Kernel (unmarked m t) := phase_kernel hm _ _
  rw [two_mul (2*|t| * (h/δ) + 2*(D+D+U))]
  apply le_trans _ (add_le_add (rows_bound hm hl hd he hu hδ hb hr) le_rfl)
  apply hk.replace (proxy_kernel hm e t)
  filter_upwards [hn] with x hx
  exact replace_row he hx hu hg hδ hh t

end Use

end Band
end
