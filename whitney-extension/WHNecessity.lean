import WHMonomial
import WHCap

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight
variable (w : Weight)

lemma short_tail {n : ℕ} (hn : 0 < n) (hs : w.R n ≤ w.R (n-1)/2) :
    w.M n ≤ (2:ℝ)^n * w.L n := by
  have hu := w.positive (n-1)
  have he := w.R_decomp (n-1)
  rw [Nat.sub_add_cancel hn] at he
  have hv : w.R (n-1) ≤ 2 / w.u (n-1) := by
    rw [show 2 / w.u (n-1) = 2 * (1/w.u (n-1)) by ring]
    linarith
  have hf : w.u (n-1) ≤ 2 * w.level n := by
    rw [level, ← mul_div_assoc, le_div_iff₀ (w.R_pos _)]
    rw [le_div_iff₀ hu] at hv
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  rw [L_product, capProduct, M]
  have htwo : (2:ℝ)^n = ∏ _i ∈ range n, (2:ℝ) := by simp
  rw [htwo, ← prod_mul_distrib]
  apply prod_le_prod (fun i _ => (w.positive i).le)
  intro i hi
  have h := w.mono (show i ≤ n-1 from by have := mem_range.mp hi; omega)
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact le_min (by linarith [w.positive i]) (h.trans hf)

def spanLength (h : ℝ) (n : ℕ) : ℝ := w.R (n-1) / (16*h)

lemma spike_read {h a B : ℝ} (hB : 0 < B) (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (hb : Bounds w (spike n a) (w.spanLength h n) B h) :
    |a| ≤ B * (16*h)^n * w.L n := by
  have hr := w.R_pos (n-1)
  have ht : 0 < w.spanLength h n := div_pos hr (by positivity)
  obtain ⟨i,hi,he⟩ := least_spec n
    (fun j => w.M j * ((n:ℝ) / w.R (n-1)) ^ (n-j))
  change w.L n = _ at he
  have hf : ((n-i).factorial:ℝ) ≤ (n:ℝ)^(n-i) := by
    exact_mod_cast (Nat.factorial_le_pow (n-i)).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hhm : h^i ≤ (16*h)^i := pow_le_pow_left₀ hh.le (by linarith) _
  have hhB := hb i _ (right_mem_Icc.mpr ht.le)
  rw [spike, if_pos hi, abs_mul, abs_of_nonneg (mon_nonneg ht.le _),
    mon, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hhB
  have hm := w.M_pos i
  apply (mul_le_mul_iff_left₀ (pow_pos ht (n-i))).mp
  apply hhB.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hhm hB.le) hm.le)
    hf (by positivity) (by positivity)).trans_eq
  rw [he, spanLength]
  have hadd (x : ℝ) : x^n = x^i * x^(n-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  rw [hadd (16*h), div_pow, div_pow]
  field_simp

theorem prefix_tower_estimate {m : ℕ} {G : ℕ → ℝ → ℝ} {h B a : ℝ} {n : ℕ}
    (hn : 0 < n) (hB : 0 < B) (hh : 0 < h)
    (ht : Tower G (w.spanLength h n)) (hb : Bounds w G (w.spanLength h n) B h)
    (ha : 0 ≤ a) (hmn : n ≤ m) (hm : w.R m ≤ w.R (n-1)/4)
    (hz : ∀ j ≤ m, (if j=n then a else 0) ≤ G j 0) :
    a ≤ 3*B * (16*h)^n * w.L n := by
  have hr := w.R_pos (n-1)
  have hp : 0 < w.spanLength h n := div_pos hr (by positivity)
  rcases le_or_gt (w.R n) (w.R (n-1)/2) with hshort|hlong
  · have ha := hb n 0 (left_mem_Icc.mpr hp.le)
    have hz0 : a ≤ G n 0 := by simpa using hz n hmn
    have h0 := hz0.trans ((le_abs_self _).trans ha)
    have hv := w.short_tail hn hshort
    have hl := w.L_pos n
    calc
      _ ≤ B * h^n * ((2:ℝ)^n * w.L n) := h0.trans
        (mul_le_mul_of_nonneg_left hv (by positivity))
      _ = B * (2*h)^n * w.L n := by rw [mul_pow]; ring
      _ ≤ 3*B * (16*h)^n * w.L n := by gcongr <;> linarith
  have hseg : 4*h*w.spanLength h n + w.R m ≤ w.R n := by
    rw [spanLength, show 4*h*(w.R (n-1)/(16*h)) = w.R (n-1)/4 by field_simp; norm_num]
    linarith
  exact (le_abs_self _).trans (w.spike_read (by positivity) hh hn
    (w.positive_spike_bound hB hh hp.le ht hb ha hmn hz hseg))

theorem positive_tower_estimate {G : ℕ → ℝ → ℝ} {h B a : ℝ} {n : ℕ}
    (hn : 0 < n) (hB : 0 < B) (hh : 0 < h)
    (ht : Tower G (w.spanLength h n)) (hb : Bounds w G (w.spanLength h n) B h)
    (ha : 0 ≤ a) (hz : ∀ j, (if j=n then a else 0) ≤ G j 0) :
    a ≤ 3*B * (16*h)^n * w.L n := by
  obtain ⟨m,hm⟩ := w.exists_tail (show 0 < w.R (n-1)/4 by
    have := w.R_pos (n-1)
    positivity)
  exact w.prefix_tower_estimate hn hB hh ht hb ha (le_max_left n m)
    ((w.R_anti.antitone (le_max_right n m)).trans hm.le) (fun j _ => hz j)

open scoped ContDiff in
/-- The sharp-profile test only requires one nonnegative jet, or a jet
    that dominates it. No compactness or category argument is used. -/
theorem positive_estimate {f : ℝ → ℝ} {U : Set ℝ} {h B a : ℝ} {n : ℕ}
    (hn : 0 < n) (hB : 0 < B) (hh : 0 < h)
    (ho : IsOpen U) (hi : Icc 0 (w.spanLength h n) ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hb : ∀ j, ∀ t ∈ Icc 0 (w.spanLength h n), |iteratedDeriv j f t| ≤ B * h^j * w.M j)
    (ha : 0 ≤ a) (hpos : ∀ j, 0 ≤ iteratedDeriv j f 0)
    (hle : a ≤ iteratedDeriv n f 0) :
    a ≤ 3*B * (16*h)^n * w.L n := by
  refine w.positive_tower_estimate hn hB hh (tower_smooth ho hi hf) hb ha ?_
  intro j
  split
  · subst j
    exact hle
  exact hpos j

end Weight

end MixedWhitney
