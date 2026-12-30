import ChordSum
import MassCharge

/-! Squaring the total hit time keeps the short and long chords
separate. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {E : Set (Ω × ℝ)}

theorem square_average {f : Ω → ℝ} (m : Measurable f) (p : ∀ x, 0 ≤ f x)
    {C : ℝ} (b : ∀ x, f x ≤ C) :
    (∫ x, f x ∂μ)^2 ≤ μ.real univ * ∫ x, (f x)^2 ∂μ := by
  have i := bounded (μ := μ) m p b
  have i2 := bounded (μ := μ) (m.pow_const (2:ℕ))
    (fun _ => sq_nonneg _) (C := C^2) (fun x => pow_le_pow_left₀ (p x) (b x) _)
  let a := ∫ x, f x ∂μ
  let r := μ.real univ
  have pr : 0 ≤ r := measureReal_nonneg
  rcases pr.eq_or_lt with eq | lt
  · have ub : a ≤ r * C := (integral_mono i (integrable_const _) b).trans_eq (by
      rw [integral_const,smul_eq_mul])
    change a^2 ≤ r * _
    rw [← eq, zero_mul] at ub
    rw [← eq, le_antisymm ub (show 0 ≤ a from integral_nonneg p)]
    simp
  have z : ∀ x, 2*a*r * f x ≤ r^2 * (f x)^2 + a^2 := by
    intro x
    nlinarith only [sq_nonneg (r*f x-a)]
  have q := integral_mono (i.const_mul (2*a*r))
    ((i2.const_mul (r^2)).add (integrable_const (a^2))) z
  simp only [Pi.add_apply, integral_add (i2.const_mul (r^2)) (integrable_const (a^2)),
    integral_const_mul, integral_const, smul_eq_mul] at q
  apply le_of_mul_le_mul_left _ lt
  change 2*a*r*a ≤ r^2 * (∫ x, (f x)^2 ∂μ) + r*a^2 at q
  change r*a^2 ≤ r*(r*(∫ x, (f x)^2 ∂μ))
  linarith

def bothMass (E : Set (Ω × ℝ)) (p : ℝ × ℝ) := μ.real (both E p.1 p.2)

theorem second_moment (h : MeasurableSet E) :
    Integrable (bothMass μ E) times ∧
    (length μ E)^2 ≤ μ.real univ * (∫ p, bothMass μ E p ∂times) := by
  let A : Set (Ω × ℝ × ℝ) := {z | (z.1,z.2.1) ∈ E ∧ (z.1,z.2.2) ∈ E}
  have m : MeasurableSet A :=
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) h).inter
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) h)
  let f := A.indicator (fun _ => (1:ℝ))
  have hf : Integrable f (μ.prod times) := (integrable_const _).indicator m
  have eq : bothMass μ E = fun p => ∫ x, f (x,p) ∂μ := by
    ext p
    have b : MeasurableSet (both E p.1 p.2) :=
      (measurable_prodMk_right h).inter (measurable_prodMk_right h)
    exact (integral_indicator_one b).symm
  have v : Measurable (fun x => clock.real (active E x)) :=
    (measurable_measure_prodMk_left (ν := clock) h).ennreal_toReal
  have hi (x : Ω) : clock.real (active E x) ≤ clock.real univ :=
    measureReal_mono (subset_univ _)
  rw [eq]
  refine ⟨hf.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ hf,integral_prod _ hf]
  refine (square_average μ v (fun _ => measureReal_nonneg) hi).trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have a : MeasurableSet (active E x) := measurable_prodMk_left h
  change (clock.real (active E x))^2 = ∫ p, (active E x ×ˢ active E x).indicator 1 p ∂times
  rw [integral_indicator_one (a.prod a),Measure.real_def,Measure.real_def,Measure.prod_prod,
      ENNReal.toReal_mul, sq]

variable {I J : Type*} [Fintype J] {code : Ω → I} {mass : J → ℝ}
    {g : J → Screen} {M : ℝ} {N : ℕ}

theorem Charge.square (H : Charge μ E code mass g M N) (h : MeasurableSet E)
    {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (sparse : ∀ j, (g j).Thin u)
    (n : ℕ) (big : 2 ≤ 2^n*r) :
    (length μ E)^2 ≤ (4*r+8*n*u)*N*M*μ.real univ * ∑ j, mass j := by
  let c := fun j => (N:ℝ) * (M*mass j)
  let f := fun j => fun p => c j * traceHit (g j) p
  have i : ∀ j ∈ Finset.univ, Integrable (f j) times :=
    fun j _ => (trace_int (g j)).const_mul (c j)
  obtain ⟨b,q⟩ := second_moment μ h
  have le : (∫ p, bothMass μ E p ∂times) ≤ ∫ p, ∑ j, f j p ∂times := by
    apply integral_mono_ae b (integrable_finset_sum _ i)
    filter_upwards [time_pairs] with p hp
    exact H.joint hp.1 hp.2
  refine q.trans ((mul_le_mul_of_nonneg_left le measureReal_nonneg).trans ?_)
  rw [integral_finset_sum _ i,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have p : 0 ≤ c j := mul_nonneg (by positivity) (mul_nonneg H.factor (H.nonneg _))
  unfold f
  rw [integral_const_mul]
  have t := dyadic_chord (g j) hr hu (sparse j) n big
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t p)
    measureReal_nonneg).trans_eq ?_
  unfold c
  ring

end FlagRecovery.Curve
