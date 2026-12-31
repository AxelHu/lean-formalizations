import Paired.Area
import Paired.LogMoment

/-! # Power savings from a single direction test -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section AreaTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}
    [FiniteDimensional ℝ E]
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Action p μ z n}
    {a : W → ℝ} {g t q : ℝ}

def strain (m : Action p μ z n) (a : W → ℝ) (x y : X) (w : W) :=
  Real.log (a w) - Real.log ‖m.dual w (n x)‖ - Real.log ‖m.dual w (n y)‖

structure AreaTest (m : Action p μ z n) (a : W → ℝ) (g : ℝ) : Prop where
  pos : ∀ w, 0 < a w
  sizeBound : ∀ w, |Real.log (a w)| ≤ 2 * Real.log (size m w)
  areaBound : ∀ w, width (m.dual w) (a w)
  mean : ∀ x y, (∫ w, strain m a x y w ∂p) ≤ -g

namespace AreaTest
variable (test : AreaTest m a g)

include test

lemma control (hu : ∀ x, ‖n x‖ = 1) (x y : X) (w : W) :
    |strain m a x y w| ≤ 4*Real.log (size m w) := by
  have h₁ := abs_le.mp (m.dual_log w (hu x)).2
  have h₂ := abs_le.mp (m.dual_log w (hu y)).2
  have h₃ := abs_le.mp (test.sizeBound w)
  unfold strain
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma comparison (hu : ∀ x, ‖n x‖ = 1) (x y : X) (w : W) :
    area (n (m.step (w,x))) (n (m.step (w,y))) ≤
      Real.exp (strain m a x y w) * area (n x) (n y) := by
  have hx := (m.dual_log w (hu x)).1
  have hy := (m.dual_log w (hu y)).1
  obtain ⟨u,hx'⟩ := m.normal w x
  obtain ⟨v,hy'⟩ := m.normal w y
  change m.dual w (n x) = _ at hx'
  change m.dual w (n y) = _ at hy'
  have hs := (test.areaBound w).bound (hu x) (n y)
  have he : area (m.dual w (n x)) (m.dual w (n y)) =
      ‖m.dual w (n x)‖ * ‖m.dual w (n y)‖ *
        area (n (m.step (w,x))) (n (m.step (w,y))) := by
    rw [hx',hy',unsigned,norm_smul,norm_smul,hu,hu,mul_one,mul_one,
      Real.norm_eq_abs,Real.norm_eq_abs]
  rw [he] at hs
  rw [strain,Real.exp_sub,Real.exp_sub,Real.exp_log (test.pos _),Real.exp_log hx,
    Real.exp_log hy,div_mul_eq_mul_div,le_div_iff₀ hy,div_mul_eq_mul_div,le_div_iff₀ hx]
  exact le_trans (le_of_eq (by ring : _ = ‖m.dual w (n x)‖ * ‖m.dual w (n y)‖ *
    area (n (m.step (w,x))) (n (m.step (w,y))))) hs

end AreaTest

end AreaTest

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}
    [FiniteDimensional ℝ E]
    {W : Type u} [MeasurableSpace W] {p : Measure W} {V : Type u} [MeasurableSpace V]
    {q : Measure V} [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {m : Action p μ z n} {l : Action q μ z n} {s : ℝ} {a : W → ℝ} {g α r : ℝ}

omit [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
lemma Coeff.lower (h : Coeff m s) (hle : α ≤ s) : Coeff m α := by
  have hm : Measurable (size m) :=
    ((measurable_const.add h.mA.norm).add h.mB.norm).add h.mt.norm
  refine ⟨h.mA,h.mB,h.mt,h.moment.mono_nonneg (hm.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun w ↦ Real.rpow_nonneg (zero_le_one.trans (amount_big ..)) _)
    (ae_of_all _ fun w ↦ Real.rpow_le_rpow_of_exponent_le (amount_big ..) hle)⟩

omit [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] [IsProbabilityMeasure μ] in
lemma AreaTest.powered (test : AreaTest m a g) (hn : Measurable n)
    (hu : ∀ x, ‖n x‖ = 1) (ht : 0 < α)
    (he : ∀ x y, Integrable (fun w ↦ Real.exp (α*strain m a x y w)) p ∧
      (∫ w, Real.exp (α*strain m a x y w) ∂p) ≤ r) :
    (sineCost hn hu ht).contracts m r := by
  intro x y
  let d := area (n x) (n y)^α
  have h₀ : 0 ≤ d := Real.rpow_nonneg (area_nonneg ..) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he x y).2 h₀)
  rw [← integral_mul_const]
  apply integral_mono ((sineCost hn hu ht).pair m x y) ((he x y).1.mul_const d)
  intro w
  have hh := Real.rpow_le_rpow (area_nonneg ..) (test.comparison hu x y w) ht.le
  rw [Real.mul_rpow (Real.exp_pos _).le (area_nonneg ..),
    Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm _ α] at hh
  exact hh

omit [IsProbabilityMeasure q] in
theorem logarithmic [Nontrivial E] {J : Type*} [Fintype J] [DecidableEq J]
    {e : Module.Basis J ℝ E}
    (base : Action q μ z n) (hf : full e q base.A)
    (hnf : ∀ c, ¬∀ᵐ w ∂q, base.A w c+base.trans w = c)
    (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hm : Coeff m s) (hs : 0 < s) (hg : 0 < g)
    (ha : (∫ w, Real.log ‖m.A w‖ ∂p) ≤ -g)
    (ht : AreaTest m a g) : incidences μ z n := by
  obtain ⟨α,r,hα,hα',hle,hr,hr',h⟩ := common_power (fun w ↦ amount_big (m.A w)
    (m.B w) (m.trans w)) hs hm.moment hg
  have hh (w : W) : |Real.log ‖m.A w‖| ≤ 4*Real.log (size m w) := by
    have hk := (m.matrix_log w).2
    linarith [abs_nonneg (Real.log ‖m.A w‖)]
  have he := (h _ hh ha).2
  have hA : (∫ w, ‖m.A w‖^α ∂p) ≤ r := by
    apply le_trans _ he
    apply le_of_eq
    apply integral_congr_ae
    exact ae_of_all _ fun w ↦ by
      dsimp only
      rw [Real.rpow_def_of_pos (m.matrix_log w).1,mul_comm]
  exact one_block base hf hnf hz hn hu (hm.lower hle) hα hα' hr hr' hA
    (ht.powered hn hu hα (fun x y ↦ h _ (ht.control hu x y) (ht.mean x y)))

end Criterion

section Spread

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B : Endo E} {a H : ℝ}

def images (A : Endo E) : Set ℝ :=
  {t | ∃ x y, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ area (A x) (A y) = t}

def spread (A : Endo E) := sSup (images A)

lemma width_op (A : Endo E) : width A (‖A‖^2) := by
  intro x y hx hy
  have h₁ := A.le_opNorm x
  have h₂ := A.le_opNorm y
  rw [hx,mul_one] at h₁
  rw [hy,mul_one] at h₂
  exact (area_bound _ _).trans ((mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _)).trans_eq
    (sq ‖A‖).symm)

lemma spread_bound (A : Endo E) : width A (spread A) := by
  intro x y hx hy
  have hb : BddAbove (images A) := by
    refine ⟨‖A‖^2,?_⟩
    rintro _ ⟨u,v,hu,hv,rfl⟩
    exact width_op A _ _ hu hv
  exact le_csSup hb ⟨x,y,hx,hy,rfl⟩

lemma spread_op (A : Endo E) {x : E} (hx : ‖x‖ = 1) : spread A ≤ ‖A‖^2 := by
  refine csSup_le ⟨_,x,x,hx,hx,rfl⟩ ?_
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact width_op A _ _ hu hv

lemma width.all (h : width A a) (x y : E) : area (A x) (A y) ≤ a * area x y := by
  by_cases hz : x = 0
  · simp [hz,area]
  have hv : ‖x‖ • (unit x hz).val = x := by
    simp [unit,smul_smul,norm_ne_zero_iff.mpr hz]
  have hh := mul_le_mul_of_nonneg_left (h.bound (unit x hz).property y) (norm_nonneg x)
  have he (v : E) : area (‖x‖ • v) y = ‖x‖ * area v y := by
    simpa using area_scale (norm_nonneg x) zero_le_one v y
  have ha : area (A x) (A y) = ‖x‖ * area (A (unit x hz)) (A y) := by
    simpa [← map_smul,hv] using
      area_scale (norm_nonneg x) zero_le_one (A (unit x hz)) (A y)
  have he' := he (unit x hz).val
  rw [hv] at he'
  rw [ha,he']
  exact hh.trans_eq (by ring)

open Submodule
open scoped InnerProductSpace

lemma unit_pair [FiniteDimensional ℝ E] [Nontrivial E] (hd : 1 < Module.finrank ℝ E) :
    ∃ x y : E, ‖x‖ = 1 ∧ area x y = 1 := by
  obtain ⟨x⟩ : Nonempty (UnitProbe E) := have_probe
  have hx := x.property
  have h : Submodule.span ℝ ({x.val} : Set E) ≠ ⊤ := by
    intro ht
    have he := finrank_span_singleton (K := ℝ) (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
    rw [ht,finrank_top] at he
    exact hd.ne he.symm
  let P := Submodule.span ℝ ({x.val} : Set E)
  have hn : Pᗮ ≠ ⊥ := fun e ↦ h (Submodule.orthogonal_eq_bot_iff.mp e)
  obtain ⟨y,hy,hy'⟩ := (Pᗮ).ne_bot_iff.mp hn
  let v := unit y hy'
  have hv : v.val ∈ Pᗮ := Pᗮ.smul_mem _ hy
  refine ⟨x.val,v.val,hx,?_⟩
  rw [area,hx,v.property,Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv]
  norm_num

end Spread

section Diagonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}
    [FiniteDimensional ℝ E]
    {W : Type u} [MeasurableSpace W] {p : Measure W} [Nontrivial E] {g : ℝ}

def gain (m : Action p μ z n) (v : E) (w : W) :=
  Real.log (spread (m.dual w)) - 2 * Real.log ‖m.dual w v‖

theorem Action.plane (m : Action p μ z n)
    (hd : 1 < Module.finrank ℝ E) (w : W) :
    0 < spread (m.dual w) ∧
      |Real.log (spread (m.dual w))| ≤ 2 * Real.log (size m w) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨x,y,hx,he⟩ := unit_pair hd
  let S := ContinuousLinearMap.adjoint (m.A w)
  have lower := (width_op S).all (m.dual w x) (m.dual w y)
  unfold S at lower
  rw [m.dual_inv,m.dual_inv,he,ContinuousLinearMap.adjoint.norm_map] at lower
  have hh := (spread_bound (m.dual w)).bound hx y
  rw [he,mul_one] at hh
  have hn := (area_nonneg ..).trans hh
  have hm : 1 ≤ size m w := amount_big ..
  have hl : 1 ≤ size m w ^ 2 * spread (m.dual w) := lower.trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (m.controls w).1 _) hh
      (area_nonneg ..) (sq_nonneg _))
  have hu : spread (m.dual w) ≤ size m w ^ 2 := by
    apply (spread_op _ hx).trans
    unfold dual
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact pow_le_pow_left₀ (norm_nonneg _) (m.controls w).2 _
  have h := log_guard (one_le_pow₀ hm) hn hl hu
  rw [Real.log_pow] at h
  norm_num at h
  exact h

omit [Nontrivial E] in
lemma average_gain (m : Action p μ z n)
    (hg : 0 < g) (x y : X)
    (hx : (∫ w, gain m (n x) w ∂p) ≤ -g) (hy : (∫ w, gain m (n y) w ∂p) ≤ -g) :
    (∫ w, strain m (fun w ↦ spread (m.dual w)) x y w ∂p) ≤ -g := by
  have he : strain m (fun w ↦ spread (m.dual w)) x y =
      fun w ↦ (1/2) * (gain m (n x) w + gain m (n y) w) := by
    funext w
    unfold strain gain
    ring
  rw [he,integral_const_mul,integral_add (negative_usable hg hx) (negative_usable hg hy)]
  linarith

theorem area_test (m : Action p μ z n) (hd : 1 < Module.finrank ℝ E)
    (hu : ∀ x, ‖n x‖ = 1) (hg : 0 < g)
    (h : ∀ v : E, ‖v‖ = 1 → (∫ w, gain m v w ∂p) ≤ -g) :
    AreaTest m (fun w ↦ spread (m.dual w)) g where
  pos w := (m.plane hd w).1
  sizeBound w := (m.plane hd w).2
  areaBound _ := spread_bound _
  mean x y := average_gain m hg x y (h _ (hu x)) (h _ (hu y))

end Diagonal

end Paired
end
