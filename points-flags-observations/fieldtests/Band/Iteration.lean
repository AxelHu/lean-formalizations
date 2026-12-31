import Band.Uniform

/-! # Cancellation on two successive pieces of the word -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Band
open Paired Pullback Alignment Tempo
open scoped ComplexConjugate
universe u

section EndValue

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

def Synced (m : Paired.Action p μ z n) (h D : ℝ) :=
  ∀ x y : E, x ≠ 0 → y ≠ 0 → p.real {w | h < nearLine (ray m w x) (ray m w y)} ≤ D

def lastValue (m : Paired.Action p μ z n) (f : E → ℂ) (e : E) (w : W) :=
  f (ray m w e)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
lemma last_meas (hm : Measurable m.B) {f : E → ℂ} (hf : Measurable f) (e : E) :
    Measurable (lastValue m f e) := hf.comp (ray_meas hm e)

omit [IsProbabilityMeasure μ] in
theorem freeze (hm : Measurable m.B) (t : ℝ) (hd : Synced m h D)
    {f : E → ℂ} (hf : Smooth f h ε) (hε : 0 ≤ ε) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖response p (unmarked m t) (lastValue m f x) x‖ ≤
    ‖response p (unmarked m t) (lastValue m f y) x‖ + (ε+2*D) := by
  have hk := phase_kernel hm (ContinuousLinearMap.id ℝ E) t
  have hi (z : E) : Integrable (fun w ↦ unmarked m t w x * lastValue m f z w) p :=
    (hk.at_input x).mul_bdd (last_meas hm hf.meas z).aestronglyMeasurable
      (ae_of_all _ fun w ↦ hf.cap (ray m w z))
  unfold response
  apply (mean_cost (hi x) (hi y)).trans
  apply add_le_add le_rfl
  apply le_trans _ (hf.coupled hε (fun w a ha ↦ ray_unit m w ha) (hd x y hx hy) hx hy)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with w
  rw [← mul_sub,norm_mul,unmarked,phase_unit,one_mul]
  rfl

end EndValue

section Weighted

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
variable [Nontrivial E]

/-- The oscillatory input is a scalar expectation of unweighted correlations. -/
def Pair (m : Paired.Action p μ z n) (ν : Measure E) (t r : ℝ) :=
  pairSize p ν (unmarked m t) ≤ r^2

theorem average (hm : Coeff m s) (hs : 0 < s) (hT : Terminal T J)
    (hn : ∀ᵐ y ∂ν, y ≠ 0) (he : 0 ≤ ε) (hd : Synced (word m k) h D)
    (hf : Smooth (sample (word m j) T t) h ε)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hp : Pair (word m k) ν t r)
    (hc : ∀ x : E, ‖x‖ = 1 → ‖sample (word m j) T t x‖ ≤ u) :
    (∫ x, ‖sample (word m (j+k)) T t x‖ ∂ν) ≤ r*u + (ε+2*D) := by
  obtain ⟨e,he'⟩ := exists_ne (0:E)
  let b := lastValue (word m k) (sample (word m j) T t) e
  have hk := (word_coeff hm hs k).mB
  have hh : Kernel (unmarked (word m k) t) := phase_kernel hk _ _
  have hb : Measurable b := last_meas hk hf.meas e
  have hb' (w) : ‖b w‖ ≤ u := hc _ (ray_unit (word m k) w he')
  have hl := hh.weighted_bound hb hb' hu hr hp
  have hi : Integrable (response (words p k) (unmarked (word m k) t) b) ν :=
    hh.response_int hb hb'
  have h₁ : Integrable (sample (word m (j+k)) T t) ν :=
    const_int (sample_meas (word_coeff hm hs _).mB _ _) (sample_one _ _ _)
  let f := response (words p k) (unmarked (word m k) t) b
  have h₂ : (∫ x, ‖sample (word m (j+k)) T t x‖ ∂ν) ≤
      ∫ x, ‖f x‖ + (ε+2*D) ∂ν := by
    refine integral_mono_ae h₁.norm (hi.norm.add (integrable_const _)) ?_
    filter_upwards [hn] with x hx
    change ‖sample (word m (j+k)) T t x‖ ≤ ‖f x‖ + (ε+2*D)
    rw [sample_add hm hs hT t j k hx]
    exact freeze hk t hd hf he hx he'
  have hf' : Integrable (fun x ↦ ‖f x‖) ν := hi.norm
  rw [integral_add hf' (integrable_const _),integral_const,probReal_univ,one_smul] at h₂
  exact h₂.trans (add_le_add hl le_rfl)

theorem amplify (hm : Coeff m s) (hs : 0 < s) (hT : Terminal T J)
    (hn : ∀ᵐ y ∂ν, y ≠ 0)
    (hν : MeasurePreserving (Function.uncurry (ray (word m k))) ((words p k).prod ν) ν)
    (he : 0 ≤ ε) (hd : Synced (word m k) h D)
    (hf : ∀ j : ℕ, Smooth (sample (word m j) T t) h ε)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hp : Pair (word m k) ν t r)
    (hc : ∀ x : E, ‖x‖ = 1 → ‖sample (word m j) T t x‖ ≤ u) (hx : x ≠ 0) :
    ‖sample (word m (j+k+k)) T t x‖ ≤ r*u + 2*(ε+2*D) := by
  apply (sample_preheat hm hs hT t (j+k) k hx).trans
  apply ((hf _).transfer he (rays_meas (word_coeff hm hs k).mB)
      (fun w y hy ↦ ray_unit _ w hy) hd hn hν hx).trans
  exact (add_le_add (average hm hs hT hn he hd (hf _) hu hr hp hc) le_rfl).trans_eq
    (by ring)

end Weighted

section Iterate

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
variable [Nontrivial E]

theorem iter (hm : Coeff m s) (hs : 0 < s) (hT : Terminal T J)
    (hn : ∀ᵐ y ∂ν, y ≠ 0)
    (hν : MeasurePreserving (Function.uncurry (ray (word m k))) ((words p k).prod ν) ν)
    (he : 0 ≤ ε) (hD : 0 ≤ D) (hd : Synced (word m k) h D)
    (hf : ∀ j : ℕ, Smooth (sample (word m j) T t) h ε)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hp : Pair (word m k) ν t r)
    (M : ℕ) (hj : (k+k)*M ≤ j) (hx : x ≠ 0) :
    ‖sample (word m j) T t x‖ ≤ r^M + 4*(ε+2*D) := by
  induction M generalizing j x with
  | zero =>
    rw [pow_zero]
    exact (sample_one ..).trans (le_add_of_nonneg_right (by positivity))
  | succ M ih =>
    rw [Nat.mul_succ] at hj
    have hj' : (k+k)*M ≤ j-(k+k) := by omega
    have ht : ∀ x : E, ‖x‖ = 1 →
        ‖sample (word m (j-(k+k))) T t x‖ ≤ r^M + 4*(ε+2*D) :=
      fun x hu ↦ ih hj' (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
    have hh := amplify hm hs hT hn hν he hd hf (by positivity) hr hp ht hx
    rw [show j-(k+k)+k+k = j by omega] at hh
    have hb : r*(4*(ε+2*D)) ≤ (1/2)*(4*(ε+2*D)) :=
      mul_le_mul_of_nonneg_right hr' (by positivity)
    rw [pow_succ']
    exact hh.trans (by linarith)

end Iterate

end Band
end
