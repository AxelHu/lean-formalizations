import LWOneSided
import WHLeibniz

/-!
Contact estimates for the partition argument. Only the one-dimensional
derivative comparisons are considered here.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Scale

open Real
variable (w : Weight)

lemma lower_product (s : ℝ) {m j : ℕ} (h : m ≤ j) :
    w.D s m * w.M j ≤ w.D s j * w.M m := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Weight.M_succ, Weight.D_succ, ← mul_assoc, mul_right_comm (w.D s j)]
    exact mul_le_mul ih (le_max_left _ _) (w.positive _).le
      (mul_nonneg (w.D_pos _ _).le (w.M_pos _).le)

lemma floor_product {s : ℝ} (hs : 0 < s) (j : ℕ) :
    ((w.order s:ℝ)/s)^j ≤ w.D s j := by
  unfold Weight.D
  calc
    _ = ∏ _i ∈ range j, ((w.order s:ℝ)/s) := by rw [prod_const,card_range]
    _ ≤ _ := prod_le_prod (fun _ _ => by positivity) fun _ _ => le_max_right _ _

lemma cancel_above {s : ℝ} (hs : 0 < s) {m j : ℕ} (hm : m ≤ w.order s)
    (hz : w.Z s = w.M m * (s/(w.order s:ℝ))^m) (hj : m ≤ j) :
    w.M j ≤ w.Z s * w.D s j := by
  rcases (w.order s).eq_zero_or_pos with h0|h0
  · have hm0 : m = 0 := by omega
    rw [hz, hm0, pow_zero, Weight.M_zero, one_mul, one_mul]
    simpa [Weight.D] using lower_product w s (show 0 ≤ j by omega)
  have hm' := w.M_pos m
  have hl : w.M m ≤ w.Z s * w.D s m := by
    rw [hz]
    apply le_trans _ (mul_le_mul_of_nonneg_left (floor_product w hs m)
      (by positivity : 0 ≤ w.M m * (s/(w.order s:ℝ))^m))
    rw [mul_assoc,← mul_pow,div_mul_div_cancel₀ (by positivity),div_self hs.ne',
      one_pow,mul_one]
  apply (mul_le_mul_iff_left₀ hm').mp
  calc
    w.M j * w.M m ≤ w.M j * (w.Z s * w.D s m) :=
      mul_le_mul_of_nonneg_left hl (w.M_pos _).le
    _ = w.Z s * (w.D s m * w.M j) := by ring
    _ ≤ w.Z s * (w.D s j * w.M m) :=
      mul_le_mul_of_nonneg_left (lower_product w s hj) (w.Z_pos hs).le
    _ = _ := by ring

/-- Above the truncation order the loss may be charged to derivative
order, leaving a slower geometric decay in the truncation order intact. -/
theorem cost_by_derivative {s : ℝ} (hs : 0 < s) (j : ℕ) :
    w.D s j * w.Z s ≤ exp (j:ℝ) * w.M j := by
  by_cases hj : w.order s ≤ j
  · apply (w.cost hs j).trans
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (Nat.cast_le.mpr hj)) (w.M_pos _).le
  suffices h : w.D s j * w.Z s ≤ w.M j from h.trans
    (le_mul_of_one_le_left (w.M_pos _).le (one_le_exp (by positivity)))
  induction j with
  | zero => simpa [Weight.D] using w.Z_le_one s
  | succ j ih =>
    rcases le_total ((w.order s:ℝ)/s) (w.u j) with h|h
    · rw [Weight.D_succ, Weight.d, max_eq_left h, Weight.M_succ, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (ih (by omega)) (w.positive _).le
    have he : w.D s (j+1) = ((w.order s:ℝ)/s)^(j+1) := by
      unfold Weight.D
      calc
        _ = ∏ _i ∈ range (j+1), ((w.order s:ℝ)/s) :=
          prod_congr rfl fun i hi => max_eq_right
            ((w.mono (Nat.le_of_lt_succ (mem_range.mp hi))).trans h)
        _ = _ := by rw [prod_const,card_range]
    rw [he]
    exact w.prefix_cost hs (by omega)

end Scale

section Contact

open Real

lemma scale_at_contact {w : Weight} {s y t : ℝ} {m j : ℕ} (hs : 0 < s)
    (hm : m ≤ w.order s) (hz : w.Z s = w.M m * (s/(w.order s:ℝ))^m)
    (hj : j < m) :
    y^m * w.M m * mon t (m-j) =
      y^j * w.Z s * ((w.order s:ℝ)/s)^j * mon ((w.order s:ℝ)*(y*t/s)) (m-j) := by
  have hn : 0 < w.order s := by omega
  have hi (z : ℝ) : z^m = z^j*z^(m-j) := by rw [← pow_add,Nat.add_sub_of_le hj.le]
  rw [hz,hi y,hi (s/(w.order s:ℝ)),mon,mon]
  simp only [div_pow,mul_pow]
  field_simp

lemma contact_decay {n l : ℕ} {z : ℝ} (hz : 0 ≤ z) (h : z ≤ 1/4) :
    (1/2:ℝ)^n * mon ((n:ℝ)*z) l ≤ (2/3:ℝ)^n := by
  have he := (Real.exp_bound_div_one_sub_of_interval hz (by linarith)).trans
    (show 1/(1-z) ≤ 4/3 by rw [div_le_iff₀ (by linarith)]; linarith)
  have hp := Real.pow_div_factorial_le_exp ((n:ℝ)*z) (by positivity) l
  apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (1/2:ℝ)^n)).trans
  rw [exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [he]) n

/-- Contact with the minimum for Z absorbs all derivatives at once.
This works for the high-order remainder, with only a finite vanishing jet. -/
theorem contact_bound {w : Weight} {G : ℕ → ℝ → ℝ} {t s y B : ℝ}
    (ht : 0 ≤ t) (hs : 0 < s) (hy : 0 < y) (hB : 0 < B) (hsmall : y*t/s ≤ 1/4)
    (hg : Tower G t) (hb : Bounds w G t (B*(1/2:ℝ)^w.order s) y)
    (hz : ∀ i < w.order s, G i 0 = 0) (j : ℕ) :
    |G j t| ≤ B*(2/3:ℝ)^w.order s*w.Z s*y^j*w.D s j := by
  obtain ⟨m,hm,he⟩ := least_spec (w.order s)
    (fun i => w.M i * (s/(w.order s:ℝ))^i)
  change w.Z s = _ at he
  rcases le_or_gt m j with hj|hj
  · apply (hb j t (right_mem_Icc.mpr ht)).trans
    have hmj := w.M_pos j
    apply (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 2/3)
        (w.order s)) hB.le) (pow_pos hy j).le)
          (cancel_above w hs hm he hj) hmj.le (by positivity)).trans_eq
    ring
  have hd := prefix_abs ht hg (fun i hi => hz i (hi.trans_le hm)) (hb m) hj.le
  have hz' := w.Z_pos hs
  have hp := contact_decay (n := w.order s) (l := m-j) (by positivity : 0 ≤ y*t/s) hsmall
  apply hd.trans
  calc
    _ = B * (1/2:ℝ)^w.order s * (y^m*w.M m*mon t (m-j)) := by ring
    _ = B * w.Z s * y^j * ((w.order s:ℝ)/s)^j *
        ((1/2:ℝ)^w.order s * mon ((w.order s:ℝ)*(y*t/s)) (m-j)) := by
          rw [scale_at_contact hs hm he hj]
          ring
    _ ≤ B * w.Z s * y^j * w.D s j * (2/3:ℝ)^w.order s :=
      mul_le_mul (mul_le_mul_of_nonneg_left (floor_product w hs j) (by positivity))
        hp (mul_nonneg (by positivity) (mon_nonneg (by positivity) _))
        (mul_nonneg (by positivity) (w.D_pos _ _).le)
    _ = _ := by ring

end Contact

section FlatProduct

open Real
open scoped ContDiff

theorem flat_contact {w : Weight} {G : ℕ → ℝ → ℝ} {t h B s : ℝ} (ht : 0 ≤ t)
    (hh : 0 < h) (hc : 0 < B) (hs : 8*h*t < s)
    (hg : Tower G t) (hb : Bounds w G t B h) (hz : ∀ i, G i 0 = 0) (j : ℕ) :
    |G j t| ≤ 2*B*(2/3:ℝ)^w.order s*w.Z s*(2*h)^j*w.D s j := by
  have hh' : 0 ≤ h*t := by positivity
  have hs' : 0 < s := by linarith
  have hf := flat_preliminary hh hc ht hg hb hz (show 4*h*t < s by linarith)
  exact contact_bound ht hs' (by positivity) (by positivity)
    ((div_le_iff₀ hs').mpr (by linarith)) hg hf (fun i _ => hz i) j

/-- The cancellation for a flat function times a cutoff at an actual point.
The cutoff derivatives only have to obey their local scale bounds there. -/
theorem flat_product {w : Weight} {f χ : ℝ → ℝ} {t h B H s : ℝ}
    (ht : 0 ≤ t) (hh : 0 < h) (hc : 0 < B) (hH : 0 ≤ H) (hs : 8*h*t < s)
    {U : Set ℝ} (ho : IsOpen U) (hi : Icc 0 t ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hχ : ContDiffAt ℝ ∞ χ t)
    (hb : ∀ i, ∀ x ∈ Icc 0 t, |iteratedDeriv i f x| ≤ B*h^i*w.M i)
    (hz : ∀ i, iteratedDeriv i f 0 = 0)
    (hp : ∀ i, |iteratedDeriv i χ t| ≤ H^i*w.D s i) (j : ℕ) :
    |iteratedDeriv j (χ*f) t| ≤
      2*B*(2/3:ℝ)^w.order s*(exp 1*(H+2*h))^j*w.M j := by
  have hg := tower_smooth ho hi hf
  have hfg := hf.contDiffAt (ho.mem_nhds (hi (right_mem_Icc.mpr ht)))
  have hs' := (by positivity : 0 ≤ 8*h*t).trans_lt hs
  have hzp := w.Z_pos hs'
  have hd := flat_contact (w := w) ht hh hc hs hg hb hz
  have he := w.leibniz (f := fun i => iteratedDeriv i χ t)
    (g := fun i => iteratedDeriv i f t) hH (by positivity : 0 ≤ 2*h)
    (by positivity : 0 ≤ 2*B*(2/3:ℝ)^w.order s*w.Z s) j (fun i _ => hp i) (fun i _ => hd i)
  have hj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top)
  rw [iteratedDeriv_mul (n := j) (hχ.of_le hj) (hfg.of_le hj)]
  apply (le_of_eq (congrArg abs (sum_congr rfl (fun i _ =>
    show (j.choose i:ℝ) * iteratedDeriv i χ t * iteratedDeriv (j-i) f t =
      iteratedDeriv i χ t * iteratedDeriv (j-i) f t * (j.choose i:ℝ) by ring)))).trans
  apply he.trans
  calc
    _ = 2*B*(2/3:ℝ)^w.order s*(H+2*h)^j*(w.D s j*w.Z s) := by ring
    _ ≤ 2*B*(2/3:ℝ)^w.order s*(H+2*h)^j*(exp (j:ℝ)*w.M j) :=
      mul_le_mul_of_nonneg_left (cost_by_derivative w hs' j) (by positivity)
    _ = _ := by
      rw [mul_pow (exp 1), ← exp_nat_mul, mul_one]
      ring

end FlatProduct

end MixedWhitney.Linear
