import MahlerCurves.Mahler
import MahlerCurves.Columns

/-! A common integer factor survives real orthogonalization.
The leading coefficient of the quotient must still be integral. -/

noncomputable section
namespace MahlerCurves
open Module Submodule Polynomial
open scoped RealInnerProductSpace Polynomial
variable {m n : ℕ}

def realPoly (p : ℤ[X]) := p.map (Int.castRingHom ℝ)
def measure (p : ℤ[X]) := ((realPoly p).map (algebraMap ℝ ℂ)).mahlerMeasure

/-- For algebraic x we can take its primitive minimal polynomial.
For transcendental x every nonzero integer polynomial qualifies. -/
structure Common (x : ℝ) (p : ℤ[X]) : Prop where
  nonzero : p ≠ 0
  divides : ∀ f : ℤ[X], (realPoly f).eval x = 0 → p ∣ f

theorem realPoly_mul (f g : ℤ[X]) : realPoly (f*g) = realPoly f * realPoly g :=
  Polynomial.map_mul _

theorem real_leading (p : ℤ[X]) : (realPoly p).leadingCoeff = (p.leadingCoeff : ℝ) :=
  leadingCoeff_map_of_injective (f := Int.castRingHom ℝ) Int.cast_injective p

theorem measure_one {p : ℤ[X]} (hp : p ≠ 0) : 1 ≤ measure p := by
  apply le_trans _ (leading_coeff_le_mahlerMeasure _)
  rw [leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective,real_leading]
  simpa using (show (1 : ℝ) ≤ |(p.leadingCoeff : ℝ)| by
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp))

theorem col_energy (x : Column n) :
    ((col n x).map (algebraMap ℝ ℂ)).mahlerMeasure ^ 2 ≤ ‖x‖^2 := by
  let p := (col n x).map (algebraMap ℝ ℂ)
  by_cases h : p = 0
  · change p.mahlerMeasure^2 ≤ _
    rw [h,mahlerMeasure_zero]
    simp
  have hn : p.natDegree < n := by
    have h' : col n x ≠ 0 := fun he => h (by simp [p,he])
    unfold p
    rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact (natDegree_lt_iff_degree_lt h').mpr (col_degree x)
  apply (mahler_sq_le_range p hn).trans
  rw [← Fin.sum_univ_eq_sum_range,EuclideanSpace.real_norm_sq_eq]
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => by simp [p,coeff_map]))

variable {p : ℤ[X]} {a : ℝ}

theorem Common.factor (hp : Common a p) {x : Column n}
    (hx : x ∈ integral _) (he : (col n x).eval a = 0) :
    ∃ t : ℤ[X], col n x = realPoly p * realPoly t := by
  obtain ⟨f,hf⟩ := col_integer hx
  change realPoly f = col n x at hf
  obtain ⟨t,ht⟩ := hp.divides f (by rwa [hf])
  exact ⟨t,by rw [← hf,ht,realPoly_mul]⟩

theorem Common.residual (hp : Common a p) {x z : Column n}
    (hx : x ∈ integral _) (he : (col n x).eval a = 0)
    (hz : realPoly p ∣ col n z) (hd : (col n z).degree < (col n x).degree) :
    measure p ^ 2 ≤ ‖x-z‖^2 := by
  obtain ⟨t,ht⟩ := hp.factor hx he
  obtain ⟨u,hu⟩ := hz
  have hp' : (realPoly p).leadingCoeff ≠ 0 := by
    rw [real_leading]
    exact Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp.nonzero)
  have hx' : col n x ≠ 0 := by
    intro h
    rw [h,degree_zero] at hd
    exact not_lt_bot hd
  have ht' : t ≠ 0 := by
    intro h
    apply hx'
    simp [ht,h,realPoly]
  have hlead : (realPoly t - u).leadingCoeff = (realPoly t).leadingCoeff := by
    have h := leadingCoeff_sub_of_degree_lt hd
    rw [ht,hu,← mul_sub,leadingCoeff_mul,leadingCoeff_mul] at h
    exact mul_left_cancel₀ hp' h
  have hq : 1 ≤ ((realPoly t - u).map (algebraMap ℝ ℂ)).mahlerMeasure := by
    apply le_trans _ (leading_coeff_le_mahlerMeasure _)
    rw [leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective,hlead,real_leading]
    simpa using (show (1 : ℝ) ≤ |(t.leadingCoeff : ℝ)| by
      exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr ht'))
  apply le_trans _ (col_energy (x-z))
  rw [map_sub,ht,hu,← mul_sub,Polynomial.map_mul,mahlerMeasure_mul]
  apply pow_le_pow_left₀ (mahlerMeasure_nonneg _) _ 2
  exact le_mul_of_one_le_right (mahlerMeasure_nonneg _) hq

theorem Common.span_dvd (hp : Common a p) {L : Submodule ℤ (Column n)}
    (h : ∀ x ∈ L, x ∈ integral _ ∧ (col n x).eval a = 0) :
    ∀ z ∈ hull L, realPoly p ∣ col n z := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,ht⟩ := hp.factor (h x hx).1 (h x hx).2
    exact ⟨realPoly t,ht⟩
  | zero => rw [map_zero]; exact dvd_zero _
  | add _ _ _ _ hi hj => rw [map_add]; exact dvd_add hi hj
  | smul s x _ hi =>
    rw [map_smul, Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hi _

end MahlerCurves
