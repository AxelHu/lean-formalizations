import Paired.Powers

/-! # Unoriented lines under the inverse transpose -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section PlaneArea

/- Area estimates from RowWalk.Angles, restricted to what is used here.
The last two lemmas use continuous maps and allow arbitrary signs. -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}

def area (x y : V) : ℝ := √(‖x‖^2 * ‖y‖^2 - (inner ℝ x y)^2)

theorem area_sq (x y : V) :
    (area x y)^2 = ‖x‖^2 * ‖y‖^2 - (inner ℝ x y)^2 := by
  unfold area
  apply Real.sq_sqrt
  rw [← mul_pow,sub_nonneg,← sq_abs (inner ℝ x y)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) _

lemma area_nonneg (x y : V) : 0 ≤ area x y := Real.sqrt_nonneg _

theorem area_bound (x y : V) : area x y ≤ ‖x‖ * ‖y‖ := by
  apply (sq_le_sq₀ (area_nonneg _ _) (by positivity)).mp
  rw [area_sq,mul_pow]
  exact sub_le_self _ (sq_nonneg _)

theorem area_unit (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : area x y ≤ 1 := by
  simpa [hx,hy] using area_bound x y

theorem area_scale {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : V) :
    area (a • x) (b • y) = a*b*area x y := by
  apply (sq_eq_sq₀ (area_nonneg _ _) (mul_nonneg (mul_nonneg ha hb) (area_nonneg _ _))).mp
  rw [area_sq,mul_pow _ (area x y),area_sq,norm_smul,norm_smul,
    Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,real_inner_smul_left,real_inner_smul_right]
  ring

theorem close_sign (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x-y‖ ≤ 2 * area x y ∨ ‖x+y‖ ≤ 2 * area x y := by
  have hs := area_nonneg x y
  have hh := area_sq x y
  rw [hx,hy] at hh
  have h₁ := abs_real_inner_le_norm x y
  rw [hx,hy,one_mul] at h₁
  rcases le_total 0 (inner ℝ x y) with hp|hn
  · left
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real,hx,hy,mul_pow,hh]
    nlinarith [abs_le.mp h₁]
  right
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_add_sq_real,hx,hy,mul_pow,hh]
  nlinarith [abs_le.mp h₁]

theorem shear (x y : V) (t : ℝ) : area x (y - t • x) = area x y := by
  apply (sq_eq_sq₀ (area_nonneg _ _) (area_nonneg _ _)).mp
  rw [area_sq,area_sq,norm_sub_sq_real,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm y x,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem residual (hx : ‖x‖ = 1) (y : V) : ‖y - (inner ℝ x y) • x‖ = area x y := by
  apply (sq_eq_sq₀ (norm_nonneg _) (area_nonneg _ _)).mp
  rw [area_sq,norm_sub_sq_real,real_inner_smul_right,
    real_inner_comm y x,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx]
  ring

theorem unsigned (x y : V) (u v : ℝ) :
    area (u • x) (v • y) = |u| * |v| * area x y := by
  apply (sq_eq_sq₀ (area_nonneg _ _)
    (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (area_nonneg _ _))).mp
  rw [area_sq,mul_pow _ (area x y),area_sq,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,real_inner_smul_left,real_inner_smul_right]
  simp only [mul_pow,sq_abs]
  ring

def width (T : Endo V) (a : ℝ) := ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → area (T x) (T y) ≤ a

lemma width.bound {a : ℝ} {T : Endo V} (h : width T a) (hx : ‖x‖ = 1) (y : V) :
    area (T x) (T y) ≤ a * area x y := by
  suffices hh : ∀ v, area (T x) (T v) ≤ a * ‖v‖ by
    have hs := hh (y - (inner ℝ x y) • x)
    rwa [map_sub,map_smul,shear,residual hx] at hs
  intro v
  by_cases hz : v = 0
  · simp [hz,area]
  have hh := h x (unit v hz) hx (unit v hz).property
  have hv : ‖v‖ • (unit v hz).val = v := by
    simp [unit,smul_smul,norm_ne_zero_iff.mpr hz]
  have hs : area (T x) (T v) = 1*‖v‖ * area (T x) (T (unit v hz)) := by
    rw [← area_scale zero_le_one (norm_nonneg _),one_smul,← map_smul,hv]
  rw [hs,one_mul,mul_comm a]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

end PlaneArea

section Sine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E} [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {t : ℝ}

def sineCost (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1) (ht : 0 < t) : Distance n where
  cost u := area (n u.1) (n u.2) ^ t
  meas := by
    letI := FiniteDimensional.proper ℝ E
    have he : Continuous (fun y : E × E ↦ area y.1 y.2) := by
      unfold area
      fun_prop
    exact (he.measurable.comp ((hn.comp measurable_fst).prodMk (hn.comp measurable_snd))).pow_const t
  nn _ := Real.rpow_nonneg (area_nonneg ..) _
  bound u := (Real.rpow_le_rpow (area_nonneg _ _) (area_unit (hu u.1) (hu u.2)) ht.le).trans_eq
    (Real.one_rpow _)
  controls := by
    intro δ hδ
    refine ⟨(δ/2)^t,by positivity,?_⟩
    intro x y h
    apply Real.rpow_le_rpow (by positivity) _ ht.le
    have hh := close_sign (hu x) (hu y)
    rw [nearLine,lt_min_iff] at h
    rcases hh with h'|h' <;> linarith

end Sine

section LogControl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}
    [FiniteDimensional ℝ E]
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Action p μ z n}
    {H a : ℝ}

omit [FiniteDimensional ℝ E] in
lemma log_guard (hH : 1 ≤ H) (ha : 0 ≤ a) (hl : 1 ≤ H*a) (hu : a ≤ H) :
    0 < a ∧ |Real.log a| ≤ Real.log H := by
  have hp := zero_lt_one.trans_le hH
  have hn : 0 < a := lt_of_le_of_ne ha fun he ↦ by
    rw [← he,mul_zero] at hl
    exact (not_le.mpr zero_lt_one) hl
  have ht : H⁻¹ ≤ a := (inv_le_iff_one_le_mul₀ hp).mpr (by rwa [mul_comm])
  have h := Real.log_le_log (inv_pos.mpr hp) ht
  rw [Real.log_inv] at h
  exact ⟨hn,abs_le.mpr ⟨h,Real.log_le_log hn hu⟩⟩

namespace Action
variable (m : Action p μ z n)

def dual (w : W) := ContinuousLinearMap.adjoint (m.B w)

lemma dual_inv (w : W) (v : E) :
    ContinuousLinearMap.adjoint (m.A w) (m.dual w v) = v := by
  letI := FiniteDimensional.complete ℝ E
  have ht : (m.B w).comp (m.A w) = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext (inverse_right (m.left w))
  unfold dual
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_comp,ht]
  simp

lemma controls (w : W) : ‖m.A w‖ ≤ size m w ∧ ‖m.B w‖ ≤ size m w := by
  unfold size amount
  constructor <;> linarith [norm_nonneg (m.A w),norm_nonneg (m.B w),norm_nonneg (m.trans w)]

lemma matrix_log [Nontrivial E] (w : W) :
    0 < ‖m.A w‖ ∧ |Real.log ‖m.A w‖| ≤ Real.log (size m w) := by
  obtain ⟨v⟩ : Nonempty (UnitProbe E) := have_probe
  have h₀ := (m.A w).le_opNorm (m.B w v.val)
  rw [m.left,v.property] at h₀
  have h₁ := (m.B w).le_opNorm v.val
  rw [v.property,mul_one] at h₁
  refine log_guard (amount_big ..) (norm_nonneg _) ?_ (m.controls w).1
  rw [mul_comm]
  exact h₀.trans (mul_le_mul_of_nonneg_left (h₁.trans (m.controls w).2) (norm_nonneg _))

lemma dual_log (w : W) {v : E} (hv : ‖v‖ = 1) :
    0 < ‖m.dual w v‖ ∧ |Real.log ‖m.dual w v‖| ≤ Real.log (size m w) := by
  letI := FiniteDimensional.complete ℝ E
  have h₀ := (ContinuousLinearMap.adjoint (m.A w)).le_opNorm (m.dual w v)
  rw [m.dual_inv,hv,ContinuousLinearMap.adjoint.norm_map] at h₀
  refine log_guard (amount_big ..) (norm_nonneg _)
    (h₀.trans (mul_le_mul_of_nonneg_right (m.controls w).1 (norm_nonneg _))) ?_
  have h₁ := (ContinuousLinearMap.adjoint (m.B w)).le_opNorm v
  rw [hv,mul_one,ContinuousLinearMap.adjoint.norm_map] at h₁
  exact h₁.trans (m.controls w).2

end Action

end LogControl

end Paired
end
