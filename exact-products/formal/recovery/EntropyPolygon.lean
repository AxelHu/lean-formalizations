import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! ### FaceMove -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

variable {ι : Type*} [DecidableEq ι]

/-- Transfer mass t from b to a. -/
def move (w : ι → ℝ) (a b : ι) (t : ℝ) : ι → ℝ :=
  fun i ↦ w i + (if i = a then t else 0) - (if i = b then t else 0)

lemma move_positive {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {a b : ι} (h : a ≠ b) {t : ℝ} (ha : 0 ≤ w a + t) (hb : 0 ≤ w b - t) :
    ∀ i, 0 ≤ move w a b t i := by
  intro i
  by_cases hi : i = a
  · simpa [move, hi, h] using ha
  by_cases hj : i = b
  · simpa [move, hj, h.symm] using hb
  simpa [move, hi, hj] using hw i

variable [Fintype ι]

lemma move_total (w : ι → ℝ) (a b : ι) (t : ℝ) :
    ∑ i, move w a b t i = ∑ i, w i := by
  simp [move, Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma move_apply (w c : ι → ℝ) (a b : ι) (t : ℝ) :
    ∑ i, move w a b t i * c i = ∑ i, w i * c i + t * (c a - c b) := by
  simp [move, add_mul, ite_mul, Finset.sum_add_distrib, sub_eq_add_neg, add_assoc]
  ring

lemma move_function (f : ℝ → ℝ) (w : ι → ℝ) {a b : ι} (h : a ≠ b) (t : ℝ) :
    ∑ i, f (move w a b t i) =
    ∑ i, f (w i) + (f (w a + t) - f (w a)) + (f (w b - t) - f (w b)) := by
  have e (i : ι) : f (move w a b t i) = f (w i) +
      (if i = a then f (w a + t)-f (w a) else 0) +
      (if i = b then f (w b - t)-f (w b) else 0) := by
    by_cases hi : i = a
    · simp [hi, move, h]
    by_cases hj : i = b
    · simp [hj, move, h.symm]
    simp [move, hi, hj]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end FlagRecovery.Polygon
end

/-! ### FaceGradient -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

/-- A coordinate of entropy plus a multiple of the coincidence probability. -/
def site (B x : ℝ) : ℝ := negMulLog x + B * x ^ 2

def change (B a b t : ℝ) : ℝ := site B (a + t) + site B (b - t)

def slope (B a b t : ℝ) : ℝ :=
  log (b - t) - log (a + t) + 2 * B * (a - b + 2 * t)

lemma change_derivative (B a b t : ℝ) (ha : 0 < a+t) (hb : 0 < b-t) :
    HasDerivAt (change B a b) (slope B a b t) t := by
  have h₁ := (hasDerivAt_id' t).const_add a
  have h₂ := (hasDerivAt_id' t).const_sub b
  have h₃ := ((hasDerivAt_negMulLog ha.ne').comp t h₁).add ((h₁.pow 2).const_mul B)
  have h₄ := ((hasDerivAt_negMulLog hb.ne').comp t h₂).add ((h₂.pow 2).const_mul B)
  convert h₃.add h₄ using 1
  unfold slope
  ring

lemma slope_derivative (B a b t : ℝ) (ha : 0 < a+t) (hb : 0 < b-t) :
    HasDerivAt (slope B a b) (4 * B - 1 / (a+t) - 1 / (b-t)) t := by
  have h₁ := ((hasDerivAt_id' t).const_add a).log ha.ne'
  have h₂ := ((hasDerivAt_id' t).const_sub b).log hb.ne'
  have h₃ := (((hasDerivAt_id' t).const_mul 2).const_add (a-b)).const_mul (2*B)
  convert (h₂.sub h₁).add h₃ using 1
  ring

lemma compare_curvature {a b x t : ℝ}
    (hx : (b-a)/2 < x) (hneg : x < 0) (ht : 0 < t) (htb : t < b) :
    1 / (a+x) + 1 / (b-x) < 1 / (a+t) + 1 / (b-t) := by
  have hb : 0 < b := ht.trans htb
  have hab : b < a := by linarith
  have hx₁ : 0 < a + x := by linarith
  have hx₂ : 0 < b - x := by linarith
  have ht₁ : 0 < a + t := by linarith
  have ht₂ : 0 < b - t := by linarith
  have hp : (a+t)*(b-t) < (a+x)*(b-x) := by
    nlinarith only [mul_pos (show 0 < t-x by linarith) (show 0 < a-b+t+x by linarith)]
  have e (z : ℝ) (hz₁ : 0 < a + z) (hz₂ : 0 < b - z) :
      1 / (a+z) + 1 / (b-z) = (a+b) / ((a+z)*(b-z)) := by
    field_simp
    ring
  rw [e x hx₁ hx₂, e t ht₁ ht₂]
  exact div_lt_div_of_pos_left (by linarith) (mul_pos ht₁ ht₂) hp

/-- At an interior minimum a pair of nonzero weights is equal.
Using Rolle's theorem twice avoids an expansion at the boundary. -/
lemma no_min {a b : ℝ} (B : ℝ) (hb : 0 < b) (hab : b < a)
    (h : ∀ t : ℝ, 0 ≤ a+t → 0 ≤ b-t → change B a b 0 ≤ change B a b t) :
    False := by
  have ha := hb.trans hab
  have hmin : IsLocalMin (change B a b) 0 := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) hb] with t ht
    exact h t (by linarith [ht.1]) (by linarith [ht.2])
  have h0 : slope B a b 0 = 0 :=
    hmin.hasDerivAt_eq_zero (change_derivative B a b 0 (by linarith) (by linarith))
  have he : slope B a b ((b-a)/2) = slope B a b 0 := by
    rw [h0, slope, show b-(b-a)/2 = a+(b-a)/2 by ring]
    ring
  have hd (t : ℝ) (ht : t ∈ Icc ((b-a)/2) (b/2)) :=
    slope_derivative B a b t (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨x,hx,heq⟩ := exists_hasDerivAt_eq_zero
    (f' := fun t ↦ 4 * B - 1 / (a+t) - 1 / (b-t))
    (show (b-a)/2 < 0 by linarith)
    (fun t ht ↦ (hd t ⟨ht.1,by linarith [ht.2]⟩).continuousAt.continuousWithinAt) he
    (fun t ht ↦ hd t ⟨ht.1.le,by linarith [ht.2]⟩)
  have hp (t : ℝ) (ht : t ∈ Icc 0 (b/2)) :=
    change_derivative B a b t (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope (change B a b) (slope B a b)
    (show 0 < b/2 by linarith)
    (fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hp t (Ioo_subset_Icc_self ht))
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope (slope B a b)
    (fun t ↦ 4 * B - 1 / (a+t) - 1 / (b-t)) hu.1
    (fun t ht ↦ (hd t ⟨by linarith [ht.1],ht.2.trans hu.2.le⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t ⟨by linarith [ht.1],ht.2.le.trans hu.2.le⟩)
  have he₁ := compare_curvature hx.1 hx.2 hv.1 (by linarith [hv.2,hu.2])
  have hn : 0 ≤ slope B a b u := by
    rw [hu']
    exact div_nonneg (sub_nonneg.mpr <| h _ (by linarith) (by linarith)) (by linarith)
  have he₂ : 0 ≤ (slope B a b u - slope B a b 0)/(u - 0) := by
    rw [h0]
    exact div_nonneg (by linarith) (by linarith [hu.1])
  linarith only [heq,he₁,hv',he₂]

end FlagRecovery.Polygon
end

/-! ### FacePrices -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

/-- A supporting line for the polygon joining consecutive uniform laws. -/
structure Price where
  A : ℝ
  B : ℝ
  nonneg : 0 ≤ B
  supports : ∀ n : ℕ, 0 < n → A ≤ log (n : ℝ) + B / n

def tariff (k : ℕ) : ℝ :=
  (k : ℝ) * (k + 1) * log (((k : ℝ) + 1) / k)

lemma tariff_bounds {k : ℕ} (hk : 0 < k) :
    (k : ℝ) < tariff k ∧ tariff k < (k : ℝ)+1 := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hq : 0 < (k : ℝ) + 1 := by positivity
  have h₁ := log_lt_sub_one_of_pos (div_pos hp hq) (by
    rw [ne_eq, div_eq_iff hq.ne']; linarith)
  have h₂ := log_lt_sub_one_of_pos (div_pos hq hp) (by
    rw [ne_eq, div_eq_iff hp.ne']; linarith)
  rw [log_div hp.ne' hq.ne'] at h₁
  rw [log_div hq.ne' hp.ne'] at h₂
  unfold tariff
  rw [log_div hq.ne' hp.ne']
  constructor
  · have h := mul_lt_mul_of_pos_left h₁ (mul_pos hp hq)
    field_simp at h
    nlinarith only [mul_lt_mul_of_pos_left h hp]
  · have h := mul_lt_mul_of_pos_left h₂ (mul_pos hp hq)
    field_simp at h
    nlinarith only [mul_lt_mul_of_pos_left h hq]

lemma price_join {k : ℕ} (hk : 0 < k) :
    log k + tariff k / k = log ((k : ℝ)+1) + tariff k / ((k : ℝ)+1) := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold tariff
  rw [log_div (by positivity) hp.ne']
  field_simp
  ring

lemma price_left {x y B : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 0 ≤ (B-x)*(x-y)) :
    log x + B / x ≤ log y + B / y := by
  have hz := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at hz
  field_simp at hz ⊢
  nlinarith only [h, mul_le_mul_of_nonneg_left hz hx.le]

def line (k : ℕ) (hk : 0 < k) : Price where
  A := log k + tariff k / k
  B := tariff k
  nonneg := (Nat.cast_nonneg _).trans (tariff_bounds hk).1.le
  supports n hn := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    rcases Nat.lt_or_ge k n with h|h
    · rw [price_join hk]
      apply price_left (by positivity) hn'
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (tariff_bounds hk).2.le)
        (sub_nonpos.mpr (by exact_mod_cast h))
    · exact price_left hk' hn' (mul_nonneg (sub_nonneg.mpr (tariff_bounds hk).1.le)
        (sub_nonneg.mpr (by exact_mod_cast h)))

end FlagRecovery.Polygon
end

/-! ### FaceEntropy -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

variable {ι : Type*} [Fintype ι]

lemma minimizing_pair {w : ι → ℝ} {B : ℝ} (hw : w ∈ stdSimplex ℝ ι)
    (hm : IsMinOn (fun v : ι → ℝ ↦ ∑ i, site B (v i)) (stdSimplex ℝ ι) w)
    {a b : ι} (hb : 0 < w b) : w a ≤ w b := by
  classical
  by_contra! h
  have he : a ≠ b := by rintro rfl; exact lt_irrefl _ h
  apply no_min B hb h
  intro t ha hb'
  have hv : move w a b t ∈ stdSimplex ℝ ι :=
    ⟨move_positive hw.1 he ha hb', (move_total w a b t).trans hw.2⟩
  have hmin : ∑ i, site B (w i) ≤ ∑ i, site B (move w a b t i) := hm hv
  rw [move_function (site B) w he t] at hmin
  simp only [change, add_zero, sub_zero]
  linarith only [hmin]

lemma minimal_cost (P : Price) {w : ι → ℝ} (hw : w ∈ stdSimplex ℝ ι)
    (hm : IsMinOn (fun v : ι → ℝ ↦ ∑ i, site P.B (v i)) (stdSimplex ℝ ι) w) :
    P.A ≤ ∑ i, site P.B (w i) := by
  classical
  let s := Finset.univ.filter (fun i ↦ 0 < w i)
  have he (i : ι) (hi : i ∉ s) : w i = 0 := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hw.1 i)
  have hs : ∑ i ∈ s, w i = 1 :=
    (Finset.sum_subset (Finset.subset_univ s) (fun i _ h ↦ he i h)).trans hw.2
  have hn : 0 < s.card := by
    by_contra! hz
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz), Finset.sum_empty] at hs
    exact zero_ne_one hs
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast hn
  have hu (i : ι) (hi : i ∈ s) : w i = (s.card : ℝ)⁻¹ := by
    have hc : ∑ j ∈ s, w j = ∑ _j ∈ s, w i := by
      refine Finset.sum_congr rfl fun j hj ↦ le_antisymm ?_ ?_
      · exact minimizing_pair hw hm (Finset.mem_filter.mp hi).2
      · exact minimizing_pair hw hm (Finset.mem_filter.mp hj).2
    rw [hs, Finset.sum_const, nsmul_eq_mul] at hc
    apply mul_left_cancel₀ hp.ne'
    rw [mul_inv_cancel₀ hp.ne']
    exact hc.symm
  calc
    P.A ≤ log (s.card : ℝ) + P.B / s.card := P.supports _ hn
    _ = ∑ _i ∈ s, site P.B (s.card : ℝ)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul, site, negMulLog, log_inv]
      field_simp
    _ = ∑ i ∈ s, site P.B (w i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hu i hi]
    _ = ∑ i, site P.B (w i) := Finset.sum_subset (Finset.subset_univ s)
      (fun i _ h ↦ by simp [he i h, site])

/-- Harremoës and Topsøe's inequality, on any finite alphabet. -/
theorem entropy_collision (P : Price) {w : ι → ℝ}
    (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    P.A ≤ (∑ i, negMulLog (w i)) + P.B * (∑ i, w i ^ 2) := by
  have hw : w ∈ stdSimplex ℝ ι := ⟨hp,hs⟩
  have hc : Continuous (fun v : ι → ℝ ↦ ∑ i, site P.B (v i)) := by
    unfold site
    fun_prop
  obtain ⟨u,hu,hm⟩ := (isCompact_stdSimplex ℝ ι).exists_isMinOn ⟨w, hw⟩ hc.continuousOn
  have h : P.A ≤ ∑ i, site P.B (w i) := (minimal_cost P hu hm).trans (hm hw)
  simpa only [site, Finset.sum_add_distrib, ← Finset.mul_sum] using h

end FlagRecovery.Polygon
end
