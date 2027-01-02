import WHSelection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open MeasureTheory
namespace BMT

/-- The integral condition includes finiteness of the Bochner integral.
    Merely bounding a totalized integral would be insufficient. -/
structure Condition (ω σ : ℝ → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  finite : ∀ t, 0 < t → IntegrableOn (fun u : ℝ => ω (t*u)/u^2) (Set.Ioi 1)
  bound : ∀ t, 0 < t → (∫ u in Set.Ioi (1:ℝ), ω (t*u)/u^2) ≤ C * (1 + σ t)

variable {ω σ : ℝ → ℝ} {C t : ℝ}

lemma block_lower (hn : ∀ x, 0 < x → 0 ≤ ω x) (hm : MonotoneOn ω (Set.Ioi 0))
    (ht : 0 < t) (hf : IntegrableOn (fun u : ℝ => ω (t*u)/u^2) (Set.Ioi 1)) (j : ℕ) :
    ω (2^j*t) * (1/2:ℝ)^(j+1) ≤
      2 * ∫ u in Set.Ioc ((2:ℝ)^j) (2^(j+1)), ω (t*u)/u^2 := by
  have hp : 0 < (2:ℝ)^j := by positivity
  have h1 : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hs : Set.Ioc ((2:ℝ)^j) (2^(j+1)) ⊆ Set.Ioi 1 :=
    fun _ hx => h1.trans_lt hx.1
  let b := ω (2^j*t) / ((2:ℝ)^(j+1))^2
  have hconst : IntegrableOn (fun _ : ℝ => b) (Set.Ioc ((2:ℝ)^j) (2^(j+1))) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hle : (∫ _u in Set.Ioc ((2:ℝ)^j) (2^(j+1)), b) ≤
      ∫ u in Set.Ioc ((2:ℝ)^j) (2^(j+1)), ω (t*u)/u^2 := by
    apply setIntegral_mono_on hconst (hf.mono_set hs) measurableSet_Ioc
    intro u hu
    have hu0 := hp.trans hu.1
    refine div_le_div₀ (hn _ (by positivity)) (hm (mul_pos hp ht) (mul_pos ht hu0) ?_)
      (by positivity) (pow_le_pow_left₀ hu0.le hu.2 _)
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_right hu.1.le ht.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2))
  rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul]
  unfold b
  rw [one_div, inv_pow, pow_succ (2:ℝ), max_eq_left (by linarith)]
  exact le_of_eq (by field_simp; ring)

lemma avg_integral (hn : ∀ x, 0 < x → 0 ≤ ω x) (hm : MonotoneOn ω (Set.Ioi 0))
    (ht : 0 < t) (hf : IntegrableOn (fun u : ℝ => ω (t*u)/u^2) (Set.Ioi 1)) (n : ℕ) :
    avg ω t n ≤ 2 * ∫ u in Set.Ioc (1:ℝ) (2^n), ω (t*u)/u^2 := by
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    have h1 : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    have h2 : (2:ℝ)^n ≤ 2^(n+1) := by rw [pow_succ]; linarith
    have hs : Set.Ioc ((2:ℝ)^n) (2^(n+1)) ⊆ Set.Ioi 1 :=
      fun _ hx => h1.trans_lt hx.1
    rw [avg_succ, ← Set.Ioc_union_Ioc_eq_Ioc h1 h2,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set hs), mul_add]
    exact add_le_add ih (block_lower hn hm ht hf n)

theorem Condition.avg_bound (h : Condition ω σ C)
    (hn : ∀ x, 0 < x → 0 ≤ ω x) (hm : MonotoneOn ω (Set.Ioi 0))
    (ht : 0 < t) (n : ℕ) : avg ω t n ≤ 2*C * (1+σ t) := by
  have hp : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi (1:ℝ)))] fun u => ω (t*u)/u^2 := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := one_pos.trans hu
    exact div_nonneg (hn _ (mul_pos ht hu0)) (sq_nonneg _)
  refine (avg_integral hn hm ht (h.finite t ht) n).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set (h.finite t ht) hp
    (Eventually.of_forall Set.Ioc_subset_Ioi_self)).trans (h.bound t ht)) (by norm_num)

end BMT

end MixedWhitney
