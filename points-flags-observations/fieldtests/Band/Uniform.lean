import Band.Terminal

/-! # A common modulus, concatenation and stationarity -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Band
open Paired Pullback Alignment Tempo
open scoped ComplexConjugate
universe u

section Regular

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

variable [Nontrivial E] {b : W → ℂ}

def modulus (t J h η C β : ℝ) : ℝ :=
  2 * |t| * (J^2 * h / η) + 2 * (C*η^β + C*η^β)

lemma mod_nn (hC : 0 < C) (he : 0 < η) (hh : 0 < h) (t J β : ℝ) :
    0 ≤ modulus t J h η C β := by
  unfold modulus
  positivity

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma continuity_bound (hl : law.{u} μ z n β C) (ht : 0 < η) (hh : 0 < h)
    (m : Paired.Action p μ z n) (hT : Terminal T J)
    (t : ℝ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hd : nearLine x y ≤ h) :
    (∫ w, ‖phase m T t w x - phase m T t w y‖ ∂p) ≤ modulus t J h η C β := by
  have h₁ := vector_tail hl m (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)) ht
  have h₂ := vector_tail hl m (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)) ht
  simp only [hx,hy,mul_one] at h₁ h₂
  unfold modulus
  refine discard (by positivity) two_pos.le
    ((measureReal_union_le ..).trans (add_le_add h₁ h₂)) (fun _ ↦ wave_diff ..) ?_
  intro w hw
  have hlog := log_abs hT ht (inverse_positive m w)
    (x := x) (y := y) (lt_of_not_ge fun hu ↦ hw (Or.inl hu))
    (lt_of_not_ge fun hu ↦ hw (Or.inr hu))
  apply (wave_lip ..).trans
  exact mul_le_mul_of_nonneg_left (hlog.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (sq_nonneg _)) ht.le)) (by positivity)

end Regular

section Uniform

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
variable [Nontrivial E] {b : W → ℂ}

omit [IsProbabilityMeasure μ] in
lemma response_smooth (hm : Measurable m.B) (hl : law.{u} μ z n β C) (ht : 0 < η) (hh : 0 < h)
    (hT : Terminal T J) (t : ℝ) (hb : Measurable b) (hu : ∀ w, ‖b w‖ ≤ 1) :
    Smooth (response p (phase m T t) b) h (modulus t J h η C β) := by
  have hk := phase_kernel hm T t
  refine ⟨hk.response_meas hb,hk.response_bound hu,?_⟩
  intro x y hx hy hd
  have hi (v : E) : Integrable (fun w ↦ phase m T t w v * b w) p :=
    (hk.at_input v).mul_bdd hb.aestronglyMeasurable (ae_of_all _ hu)
  unfold response
  erw [← integral_sub (hi x) (hi y)]
  have hj : Integrable (fun w ↦ ‖phase m T t w x - phase m T t w y‖) p :=
    ((hk.at_input x).sub (hk.at_input y)).norm
  refine (norm_integral_le_of_norm_le hj ?_).trans (continuity_bound hl ht hh m hT t hx hy hd)
  filter_upwards with w
  rw [← sub_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hu w)

omit [IsProbabilityMeasure μ] in
lemma sample_smooth (hm : Measurable m.B) (hl : law.{u} μ z n β C) (ht : 0 < η) (hh : 0 < h)
    (hT : Terminal T J) (t : ℝ) :
    Smooth (sample m T t) h (modulus t J h η C β) := by
  have he := response_smooth hm hl ht hh hT t (b := fun _ ↦ 1)
    measurable_const (fun _ ↦ (norm_one (α := ℂ)).le)
  have eq : response p (phase m T t) (fun _ ↦ 1) = sample m T t := by
    funext x
    simp only [response,sample,mul_one]
  exact eq ▸ he

end Uniform

section Combine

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

lemma sample_add (hm : Coeff m s) (hs : 0 < s) (hT : Terminal T J) (t : ℝ)
    (j k : ℕ) (hx : x ≠ 0) :
    sample (word m (j+k)) T t x =
      ∫ w, unmarked (word m k) t w x * sample (word m j) T t (ray (word m k) w x)
        ∂words p k := by
  let f (w) := phase (word m (j+k)) T t w x
  have hi := phase_int (word_coeff hm hs (j+k)).mB T t x
  have hl := splice_law p j k
  have h₁ := hl.integrable_comp_of_integrable hi
  refine (hl.integral_comp' f).symm.trans ((integral_prod _ h₁).trans ?_)
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  refine Eq.trans ?_ (integral_const_mul (μ := words p j)
    (unmarked (word m k) t w x)
    (fun u ↦ phase (word m j) T t u (ray (word m k) w x)))
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  change phase (word m (j+k)) T t (splice W j k (w,u)) x = _
  rw [phase, splice_B, ContinuousLinearMap.comp_apply]
  exact expand _ _ hT t w u hx

lemma sample_preheat (hm : Coeff m s) (hs : 0 < s) (hT : Terminal T J) (t : ℝ)
    (j k : ℕ) (hx : x ≠ 0) :
    ‖sample (word m (j+k)) T t x‖ ≤
      ∫ w, ‖sample (word m j) T t (ray (word m k) w x)‖ ∂words p k := by
  rw [sample_add hm hs hT t j k hx]
  apply (norm_integral_le_integral_norm _).trans_eq
  exact integral_congr_ae (ae_of_all _ fun w ↦ by simp only [norm_mul,unmarked,phase_unit,one_mul])

end Combine

section Invariant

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

structure Invariant (m : Paired.Action p μ z n) (ν : Measure E) : Prop where
  unit : ∀ᵐ y ∂ν, ‖y‖ = 1
  push : MeasurePreserving (Function.uncurry (ray m)) (p.prod ν) ν

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [IsProbabilityMeasure ν]
    [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma Invariant.nonzero (h : Invariant m ν) : ∀ᵐ y ∂ν, y ≠ 0 := by
  filter_upwards [h.unit] with y hy
  exact norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)

omit [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma ray_first (m : Paired.Action p μ z n) (k : ℕ) (w : Fin (k+1) → W) (x : E) :
    ray (word m (k+1)) w x =
    ray (word m k) (separate W k w).2 (ray m (separate W k w).1 x) := by
  let S := m.B (separate W k w).1
  let T := (word m k).B (separate W k w).2
  change axis (T (S x)) = axis (T (axis (S x)))
  by_cases he : S x = 0
  · simp [he,axis]
  have hp := norm_pos_iff.mpr he
  rw [show axis (S x) = ‖S x‖⁻¹ • S x from rfl, map_smul,axis_multiple (inv_pos.mpr hp)]

lemma Invariant.all (h : Invariant m ν) (hm : Coeff m s) (hs : 0 < s) (k : ℕ) :
    Invariant (word m k) ν := by
  induction k with
  | zero =>
    refine ⟨h.unit, rays_meas (word_coeff hm hs _).mB, ?_⟩
    have hu : MeasurePreserving Prod.snd ((words p 0).prod ν) ν := measurePreserving_snd
    refine (Measure.map_congr ?_).trans hu.map_eq
    filter_upwards [hu.quasiMeasurePreserving.ae h.unit] with v hv
    change axis v.2 = v.2
    change ‖v.2‖ = 1 at hv
    rw [axis,hv,inv_one,one_smul]
  | succ k ih =>
    have hp : MeasurePreserving (Prod.swap ∘ (separate W k)) (words p (k+1))
        ((words p k).prod p) := Measure.measurePreserving_swap.comp (splitLaw p k)
    have hg := (measurePreserving_prodAssoc (words p k) p ν).comp
      (hp.prod (MeasurePreserving.id ν))
    have hf := ((MeasurePreserving.id (words p k)).prod h.push).comp hg
    have hj := ih.push.comp hf
    refine ⟨h.unit,rays_meas (word_coeff hm hs _).mB,?_⟩
    refine (Measure.map_congr ?_).trans hj.map_eq
    exact ae_of_all _ (fun v ↦ ray_first m k v.1 v.2)

end Invariant

end Band
end
