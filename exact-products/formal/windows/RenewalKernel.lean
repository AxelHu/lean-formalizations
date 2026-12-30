import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Archimedean

/-! ### RenewalBalance -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

/-- A renewal function with unit forcing and nonnegative increments.
The definition is also useful for a countable presentation of a lattice law. -/
structure Equation (ι : Type*) where
  p : ι → ℝ
  positive : ∀ i, 0 ≤ p i
  total : HasSum p 1
  loss : ι → ℝ
  step : ∀ i, 0 < loss i
  G : ℝ → ℝ
  increasing : Monotone G
  balance : ∀ t, HasSum (fun i ↦ p i * (G t - G (t - loss i))) (if 0 ≤ t then 1 else 0)

variable {ι : Type*} (R : Equation ι)
namespace Equation

/-- Expected number of renewals in the left-open interval of width b ending at t. -/
def mass (b t : ℝ) : ℝ := R.G t - R.G (t - b)

lemma nonneg {b : ℝ} (hb : 0 ≤ b) (t : ℝ) : 0 ≤ R.mass b t :=
  sub_nonneg.mpr (R.increasing (sub_le_self _ hb))

lemma width_mono (t : ℝ) : Monotone (fun b ↦ R.mass b t) := by
  intro a b h
  unfold mass
  exact sub_le_sub_left (R.increasing (sub_le_sub_left h t)) _

lemma paid (t : ℝ) (F : Finset ι) :
    ∑ i ∈ F, R.p i * R.mass (R.loss i) t ≤ 1 := by
  have h : HasSum (fun i ↦ R.p i * R.mass (R.loss i) t) (if 0 ≤ t then 1 else 0) :=
    R.balance t
  have q := h.summable.sum_le_tsum F (fun i _ ↦ mul_nonneg (R.positive i)
    (R.nonneg (R.step i).le t))
  rw [h.tsum_eq] at q
  exact q.trans (by split <;> simp)

lemma bounded (i : ι) (hi : 0 < R.p i) (t : ℝ) : R.mass (R.loss i) t ≤ 1 / R.p i := by
  apply (le_div_iff₀ hi).mpr
  simpa [mul_comm] using R.paid t {i}

lemma harmonic {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t) :
    HasSum (fun i ↦ R.p i * R.mass b (t - R.loss i)) (R.mass b t) := by
  have h := R.balance t
  have k := R.balance (t-b)
  rw [if_pos (hb.trans ht)] at h
  rw [if_pos (sub_nonneg.mpr ht)] at k
  have e := (R.total.mul_right (R.mass b t)).sub (h.sub k)
  rw [one_mul,sub_self,sub_zero] at e
  refine e.congr_fun fun i ↦ ?_
  unfold mass
  rw [sub_right_comm t b (R.loss i)]
  ring

end Equation

end RenewalWindow
end

/-! ### RenewalMaximal -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

/-- A bounded nonnegative function either goes to zero or has
a positive asymptotic maximum attained along a sequence. -/
lemma maximal {f : ℝ → ℝ} {C : ℝ} (pos : ∀ t, 0 ≤ f t) (bd : ∀ t, f t ≤ C)
    (bad : ¬ Tendsto f atTop (𝓝 0)) :
    ∃ M : ℝ, 0 < M ∧ (∀ b > M, ∀ᶠ t in atTop, f t < b) ∧
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ f (t n)) atTop (𝓝 M) := by
  have upper : IsBoundedUnder (· ≤ ·) atTop f := ⟨C,eventually_map.mpr (Eventually.of_forall bd)⟩
  have lower : IsBoundedUnder (· ≥ ·) atTop f := ⟨0,eventually_map.mpr (Eventually.of_forall pos)⟩
  let M := limsup f atTop
  have hmax (z : ℝ) (hz : M < z) : ∀ᶠ t in atTop, f t < z :=
    eventually_lt_of_limsup_lt hz upper
  have hm : 0 < M := by
    by_contra! h
    exact bad (tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun t ↦
      ha.trans_le (pos t), fun b hb ↦ hmax b (h.trans_lt hb)⟩)
  refine ⟨M,hm,hmax,?_⟩
  have seq (n : ℕ) : ∃ t : ℝ, M - 1/(n+1:ℝ) < f t ∧ (n:ℝ) ≤ t := by
    have l : M - 1/(n+1:ℝ) < M := sub_lt_self _ (by positivity)
    exact ((frequently_lt_of_lt_limsup lower.isCoboundedUnder_le l).and_eventually
      (eventually_ge_atTop (n:ℝ))).exists
  choose t ht using seq
  have ha : Tendsto t atTop atTop := tendsto_atTop.mpr fun b ↦ by
    filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) b] with n hn
    exact hn.trans (ht n).2
  refine ⟨t,ha,tendsto_order.mpr ⟨?_,fun b hb ↦ ha.eventually (hmax b hb)⟩⟩
  intro b hb
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
  filter_upwards [eventually_ge_atTop k] with n hn
  have h : (1:ℝ)/((n:ℝ)+1) ≤ 1/((k:ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (by exact_mod_cast hn) _
  exact lt_trans (by linarith) (ht n).1

lemma shift_to_infty {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (b : ℝ) :
    Tendsto (fun n ↦ t n-b) atTop atTop := by
  refine tendsto_atTop.mpr fun x ↦ ?_
  filter_upwards [tendsto_atTop.1 ht (x+b)] with n hn
  exact le_sub_iff_add_le.mpr hn

end RenewalWindow
end

/-! ### RenewalPrevious -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

namespace Equation

variable {ι : Type*} (R : Equation ι)

/-- Equality at an asymptotic maximum propagates backwards by one supported
step. Truncate the excess above M before taking the expectation. -/
lemma previous (i : ι) (hi : 0 < R.p i) {M : ℝ} (hm : 0 < M)
    (upper : ∀ b > M, ∀ᶠ x in atTop, R.mass (R.loss i) x < b)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (h : Tendsto (fun n ↦ R.mass (R.loss i) (t n)) atTop (𝓝 M)) :
    Tendsto (fun n ↦ R.mass (R.loss i) (t n - R.loss i)) atTop (𝓝 M) := by
  let u := R.mass (R.loss i)
  let B := 1 / R.p i
  let e := fun n j ↦ R.p j * max (u (t n - R.loss j) - M) 0
  have pos (n : ℕ) (j : ι) : 0 ≤ e n j :=
    mul_nonneg (R.positive j) (le_max_right _ _)
  have bd (n : ℕ) (j : ι) : e n j ≤ R.p j * B := by
    apply mul_le_mul_of_nonneg_left _ (R.positive j)
    apply max_le
    · exact (sub_le_self _ hm.le).trans (R.bounded i hi _)
    · exact div_nonneg zero_le_one hi.le
  have seq (j : ι) : Tendsto (fun n ↦ e n j) atTop (𝓝 0) := by
    have lim : Tendsto (fun n ↦ max (u (t n - R.loss j)-M) 0) atTop (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun _ ↦
        ha.trans_le (le_max_right _ _), ?_⟩
      intro b hb
      filter_upwards [(shift_to_infty ht (R.loss j)).eventually
        (upper (b+M) (lt_add_of_pos_left _ hb))] with n hn
      exact max_lt (sub_lt_iff_lt_add.mpr hn) hb
    simpa only [mul_zero] using lim.const_mul (R.p j)
  have cap := (R.total.mul_right B).summable
  have sm (n : ℕ) : Summable (e n) :=
    Summable.of_nonneg_of_le (pos n) (bd n) cap
  have z : Tendsto (fun n ↦ ∑' j, e n j) atTop (𝓝 0) := by
    have v := tendsto_tsum_of_dominated_convergence (f := e) (g := fun _ ↦ (0:ℝ)) cap seq
      (Eventually.of_forall fun n j ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pos n j)]
        exact bd n j)
    simpa using v
  have l : Tendsto (fun n ↦ (2 * ∑' j, e n j - (u (t n)-M)) / R.p i) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_self, zero_div] using
      ((z.const_mul 2).sub (h.sub_const M)).div_const (R.p i)
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [tendsto_atTop.1 ht (R.loss i)] with n hn
  have k := (R.harmonic (R.step i).le hn).sub (R.total.mul_right M)
  rw [one_mul] at k
  have s : HasSum (fun j ↦ R.p j * |u (t n - R.loss j) - M|)
      (2 * ∑' j, e n j - (u (t n)-M)) := by
    refine (((sm n).hasSum.mul_left 2).sub k).congr_fun fun j ↦ ?_
    unfold e u
    rw [abs_eq_max_neg]
    rcases le_total (R.mass (R.loss i) (t n - R.loss j) - M) 0 with q | q
    · rw [max_eq_right (by linarith : R.mass (R.loss i) (t n - R.loss j) - M ≤
        -(R.mass (R.loss i) (t n - R.loss j) - M)),max_eq_right q]
      ring
    · rw [max_eq_left (by linarith : -(R.mass (R.loss i) (t n - R.loss j) - M) ≤
        R.mass (R.loss i) (t n - R.loss j) - M),max_eq_left q]
      ring
  have g := s.summable.le_tsum i (fun j _ ↦ mul_nonneg (R.positive j) (abs_nonneg _))
  rw [s.tsum_eq] at g
  rw [Real.dist_eq, le_div_iff₀ hi, mul_comm]
  exact g

end Equation

end RenewalWindow
end

/-! ### RenewalWidths -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

namespace Equation

variable {ι : Type*} (R : Equation ι)

/-- Exact partition into increments of one chosen width. -/
lemma successive (a t : ℝ) (m : ℕ) :
    R.mass ((m+1:ℝ)*a) t =
      R.mass ((m:ℝ)*a) t + R.mass a (t - (m:ℝ)*a) := by
  unfold mass
  rw [add_mul, one_mul, ← sub_sub]
  ring

lemma propagated (i : ι) (hi : 0 < R.p i) {M : ℝ} (hm : 0 < M)
    (upper : ∀ b > M, ∀ᶠ x in atTop, R.mass (R.loss i) x < b)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (h : Tendsto (fun n ↦ R.mass (R.loss i) (t n)) atTop (𝓝 M)) (m : ℕ) :
    Tendsto (fun n ↦ R.mass ((m:ℝ)*R.loss i) (t n)) atTop (𝓝 (m*M)) ∧
    Tendsto (fun n ↦ R.mass (R.loss i) (t n - (m:ℝ)*R.loss i)) atTop (𝓝 M) := by
  induction m with
  | zero =>
    constructor
    · simp [mass]
    · simpa using h
  | succ k ih =>
    have l := R.previous i hi hm upper (shift_to_infty ht (k*R.loss i)) ih.2
    constructor
    · simp only [Nat.cast_succ, R.successive]
      rw [add_mul, one_mul]
      exact ih.1.add ih.2
    · simp only [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact l

lemma multiples (a : ℝ)
    (h : Tendsto (R.mass a) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (R.mass ((m:ℝ)*a)) atTop (𝓝 0) := by
  induction m with
  | zero =>
    have e : R.mass 0 = fun _ ↦ 0 := by funext x; simp [mass]
    rw [Nat.cast_zero,zero_mul,e]
    exact tendsto_const_nhds
  | succ k ih =>
    have b : Tendsto (fun x : ℝ ↦ x - (k:ℝ)*a) atTop atTop := by
      refine tendsto_atTop.mpr fun y ↦ ?_
      filter_upwards [eventually_ge_atTop (y+k*a)] with x hx
      exact le_sub_iff_add_le.mpr hx
    have e := ih.add (h.comp b)
    rw [zero_add] at e
    rw [Nat.cast_succ]
    exact e.congr' (Eventually.of_forall fun x ↦ (R.successive a x k).symm)

end Equation

end RenewalWindow
end

/-! ### RenewalVanishing -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

namespace Equation

variable {ι : Type*} (R : Equation ι)

/-- Positive mass in the limit forces an explicit finite bound on the mean.
Only finite sums of losses are used, so no extended-real cancellation occurs. -/
theorem finite_if_visible (i : ι) (hi : 0 < R.p i)
    (bad : ¬ Tendsto (R.mass (R.loss i)) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ F : Finset ι, ∑ j ∈ F, R.p j * R.loss j ≤ C := by
  obtain ⟨M, hm, hu, t, ht, hx⟩ := maximal (R.nonneg (R.step i).le) (R.bounded i hi) bad
  let a := R.loss i
  have ha : 0 < a := R.step i
  let k := fun j ↦ ⌊R.loss j / a⌋₊
  have fit (j : ι) : (k j:ℝ)*a ≤ R.loss j :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (R.step j).le ha.le))
  have extra (j : ι) : R.loss j ≤ ((k j:ℝ)+1)*a :=
    ((div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (R.loss j/a))).le
  refine ⟨(1/M+1)*a,fun F ↦ ?_⟩
  have g (j : ι) : Tendsto (fun n ↦ R.p j * R.mass ((k j:ℝ)*a) (t n))
      atTop (𝓝 (R.p j * ((k j:ℝ)*M))) :=
    (R.propagated i hi hm hu ht hx (k j)).1.const_mul _
  have bound : ∑ j ∈ F, R.p j * ((k j:ℝ)*M) ≤ 1 := by
    apply le_of_tendsto (tendsto_finset_sum F (fun j _ ↦ g j))
    refine Eventually.of_forall fun n ↦ le_trans ?_ (R.paid (t n) F)
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (R.width_mono (t n) (fit j)) (R.positive j)
  have h₁ : ∑ j ∈ F, R.p j * (k j:ℝ) ≤ 1/M := by
    rw [le_div_iff₀ hm, Finset.sum_mul]
    simpa only [mul_assoc] using bound
  have h₂ : ∑ j ∈ F, R.p j ≤ 1 := by
    have l := R.total.summable.sum_le_tsum F (fun j _ ↦ R.positive j)
    rwa [R.total.tsum_eq] at l
  refine le_trans (Finset.sum_le_sum (s := F) (fun j _ ↦
    mul_le_mul_of_nonneg_left (extra j) (R.positive j))) ?_
  change ∑ j ∈ F, R.p j * (((k j:ℝ)+1)*a) ≤ _
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  simp only [mul_add, mul_one, Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) ha.le

/-- The infinite-mean window theorem for a countably supported law. -/
theorem window (i : ι) (hi : 0 < R.p i)
    (infinite : ¬ Summable (fun j ↦ R.p j * R.loss j))
    {b : ℝ} (hb : 0 ≤ b) : Tendsto (R.mass b) atTop (𝓝 0) := by
  have small : Tendsto (R.mass (R.loss i)) atTop (𝓝 0) := by
    by_contra h
    obtain ⟨C,hC⟩ := R.finite_if_visible i hi h
    exact infinite (summable_of_sum_le (fun j ↦ mul_nonneg (R.positive j) (R.step j).le) hC)
  obtain ⟨m, hm⟩ := exists_nat_gt (b/R.loss i)
  have u := ((div_lt_iff₀ (R.step i)).mp hm).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (R.multiples (R.loss i) small m) (Eventually.of_forall (R.nonneg hb)) ?_
  exact Eventually.of_forall fun t ↦ R.width_mono t u

end Equation

end RenewalWindow
end
