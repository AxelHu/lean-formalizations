import WHPropagation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
open scoped ContDiff

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

/-- A tower of successive derivatives on a compact interval.
    No global bounds outside this interval are required. -/
def Tower (F : ℕ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ i, ∀ t ∈ Icc 0 T, HasDerivAt (F i) (F (i+1) t) t

def Bounds (w : Weight) (F : ℕ → ℝ → ℝ) (T C h : ℝ) : Prop :=
  ∀ i, ∀ t ∈ Icc 0 T, |F i t| ≤ C * h^i * w.M i

lemma tower_smooth {f : ℝ → ℝ} {T : ℝ} {U : Set ℝ}
    (ho : IsOpen U) (hi : Icc 0 T ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    Tower (fun i => iteratedDeriv i f) T := by
  have hd (j : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv j f) U := by
    induction j with
    | zero => rwa [iteratedDeriv_zero]
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen ho (by simp)
  intro i t ht
  have hx := ((hd i).contDiffAt (ho.mem_nhds (hi ht))).differentiableAt (by simp)
  change HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i+1) f t) t
  rw [iteratedDeriv_succ]
  exact hx.hasDerivAt

namespace Weight
variable (w : Weight)

def normProfile (F : ℕ → ℝ → ℝ) (C h : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  F i t / (C * (2*h)^i * w.M i)

lemma sum_steps {n m : ℕ} (hm : n ≤ m) (h : ℝ) :
    ∑ j ∈ Finset.Ico n m, Propagation.step (fun i => h*w.u i) j =
      (w.R n - w.R m) / (4*h) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih, Propagation.step]
    have he : w.R n - w.R (m+1) = w.R n - w.R m + 1/w.u m := by
      linarith only [w.R_decomp m]
    rw [he,add_div,div_div,← mul_assoc,mul_comm (4*h)]

theorem prefix_decay {m : ℕ} {F : ℕ → ℝ → ℝ} {T C h : ℝ} (hc : 0 < C) (hh : 0 < h)
    (ht : Tower F T) (hb : Bounds w F T C h) (hz : ∀ j ≤ m, F j 0 ≤ 0)
    (hT : 0 ≤ T) {n : ℕ} (hm : n ≤ m) (hs : 4*h*T + w.R m ≤ w.R n) (j : ℕ) :
    F j T ≤ C * (2:ℝ)^j / (2:ℝ)^n * h^j * w.M j := by
  let u := w.normProfile F C h
  let a : ℕ → ℝ := fun i => h * w.u i
  have hchain : Propagation.Chain u a T := by
    refine ⟨fun i => mul_pos hh (w.positive i),
      fun _ _ hij => mul_le_mul_of_nonneg_left (w.mono hij) hh.le, ?_, ?_⟩
    · intro i t hx
      have hm := w.M_pos i
      unfold u normProfile
      apply (div_le_iff₀ (by positivity)).mpr
      apply (le_abs_self _).trans
      apply (hb i t hx).trans_eq
      rw [div_pow, one_pow, mul_pow]
      field_simp
    · intro i t hx
      have hm := w.M_pos i
      have hu := w.positive i
      convert (ht i t hx).div_const (C * (2*h)^i * w.M i) using 1
      unfold u normProfile a
      rw [M_succ, pow_succ]
      field_simp
  have hx : Propagation.Bound u n T := by
    refine hchain.sign_finite ?_ hT hm ?_
    · intro i hi
      have hm' := w.M_pos i
      exact div_nonpos_of_nonpos_of_nonneg (hz i hi) (by positivity : 0 ≤ C * (2*h)^i * w.M i)
    · rw [w.sum_steps hm h, le_div_iff₀ (by positivity)]
      linarith only [hs]
  have hv := hx j
  have hm := w.M_pos j
  unfold u normProfile at hv
  rw [div_le_iff₀ (by positivity)] at hv
  apply hv.trans_eq
  rw [div_pow, one_pow, mul_pow]
  field_simp

theorem upper_decay {F : ℕ → ℝ → ℝ} {T C h : ℝ} (hc : 0 < C) (hh : 0 < h)
    (ht : Tower F T) (hb : Bounds w F T C h) (hz : ∀ j, F j 0 ≤ 0)
    (hT : 0 ≤ T) {n : ℕ} (hs : 4*h*T < w.R n) (j : ℕ) :
    F j T ≤ C * (2:ℝ)^j / (2:ℝ)^n * h^j * w.M j := by
  obtain ⟨m,hm⟩ := w.exists_tail (sub_pos.mpr hs)
  have hnm : n ≤ m := (w.R_anti.lt_iff_gt.mp
    (show w.R m < w.R n by nlinarith [mul_nonneg hh.le hT])).le
  exact w.prefix_decay hc hh ht hb (fun i _ => hz i) hT hnm (by linarith only [hm]) j

theorem decay {F : ℕ → ℝ → ℝ} {T C h : ℝ} (hc : 0 < C) (hh : 0 < h)
    (ht : Tower F T) (hb : Bounds w F T C h) (hz : ∀ j, F j 0 = 0)
    (hT : 0 ≤ T) {n : ℕ} (hs : 4*h*T < w.R n) (j : ℕ) :
    |F j T| ≤ C * (2:ℝ)^j / (2:ℝ)^n * h^j * w.M j := by
  apply abs_le'.mpr
  constructor
  · exact w.upper_decay hc hh ht hb (fun i => (hz i).le) hT hs j
  have hneg : Tower (fun i t => -(F i t)) T := fun i t h => (ht i t h).neg
  have hbn : Bounds w (fun i t => -(F i t)) T C h :=
    fun i t htt => by simpa using hb i t htt
  exact w.upper_decay hc hh hneg hbn (fun i => by simp [hz i]) hT hs j

end Weight

end MixedWhitney
