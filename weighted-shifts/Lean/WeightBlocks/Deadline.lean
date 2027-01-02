module
public import WeightBlocks.Threshold

/-!
# Choosing the length of a scale interval
Conserve a logarithmic budget with a fixed sample pool.  The threshold
depends on the law, never on the pool outcome.  The dyadic proof avoids
integration and is uniform in the number of possible readings.
-/

@[expose] public section
namespace WeightBlocks.Deadline
noncomputable section
open Finset Real

variable {X : Type*} [Fintype X] {p S : X → ℝ} {K G L a r : ℝ}

def truncated (p S : X → ℝ) (r : ℝ) := ∑ x, p x * min (S x) r

def hit (p S : X → ℝ) (t : ℝ) := ∑ x with t ≤ S x, p x

theorem dyad (hp : ∀ x, 0 ≤ p x) (hr : 0 ≤ r) :
    truncated p S r ≤ truncated p S (r/2) + (r/2)*hit p S (r/2) := by
  unfold truncated hit
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i hx
    rw [min_eq_right hx]
    have hm := mul_le_mul_of_nonneg_left (min_le_right (S x) r) (hp x)
    linarith only [hm]
  · rename_i hx
    have ht := le_of_not_ge hx
    rw [min_eq_left ht, min_eq_left (ht.trans (by linarith)), mul_zero, add_zero]

theorem integrate_small_tails (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hk : 1 < K) (ha : 0 < a) (hg : G ≤ K)
    (ht : ∀ t, a ≤ t → t ≤ G → hit p S t * log K ≤ log (K/t))
    (n : ℕ) (hr : 0 < r) (hrg : r ≤ G) (hn : r ≤ 2^n*a) :
    truncated p S r * log K ≤ 2*a*log K + r*(2+log (K/r)) := by
  have hl := log_pos hk
  have hsmall {r : ℝ} (hr : 0 < r) (hrg : r ≤ G) (hb : r ≤ 2*a) :
      truncated p S r * log K ≤ 2*a*log K + r*(2+log (K/r)) := by
    have h₀ : 0 ≤ r*(2+log (K/r)) :=
      mul_nonneg hr.le (add_nonneg (by norm_num)
      (log_nonneg ((one_le_div hr).mpr (hrg.trans hg))))
    have hm : truncated p S r ≤ 2*a := by
      calc
        _ ≤ ∑ x, p x * (2*a) := sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hb) (hp x)
        _ = 2*a := by rw [← sum_mul, hp₁, one_mul]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hm hl.le) h₀
  induction n generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact hsmall hr hrg (by linarith)
  | succ n ih =>
    rcases le_or_gt r (2*a) with hr'|hr'
    · exact hsmall hr hrg hr'
    rw [pow_succ] at hn
    have hs := ih (r:=r/2) (by positivity) (by linarith) (by linarith)
    have hu := mul_le_mul_of_nonneg_right (dyad (S:=S) hp hr.le) hl.le
    have htop := mul_le_mul_of_nonneg_left (ht (r/2) (by linarith) (by linarith))
      (by positivity : 0 ≤ r/2)
    have he : log (K/(r/2)) = log (K/r) + log 2 := by
      rw [show K/(r/2) = K/r*2 by ring, log_mul (by positivity) (by norm_num)]
    rw [he] at hs htop
    have hc := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) hr.le
    linarith only [hu,hs,htop,hc]

theorem truncation_moment (hp : ∀ x, 0 ≤ p x) (hs : ∀ x, 0 ≤ S x)
    (hg : 0 < G) (hL : L ≤ 10000*G) (h₁ : ∑ x, p x * S x = L)
    (h₂ : ∑ x, p x * S x ^ 2 ≤ L^2+18*L*G) :
    L ≤ 40072 * truncated p S G := by
  have hL₀ := h₁ ▸ sum_nonneg (s:=univ) (fun x _ => mul_nonneg (hp x) (hs x))
  have hpw (x : X) : 20036 * G * S x ≤
      20036^2 * G * min (S x) G + S x ^ 2 := by
    by_cases h : S x ≤ 20036*G
    · have ht : S x ≤ 20036*min (S x) G := by
        rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 20036)]
        exact le_min (by linarith only [hs x]) h
      linarith only [mul_le_mul_of_nonneg_left ht hg.le,sq_nonneg (S x)]
    · have ht : 0 ≤ G * min (S x) G := mul_nonneg hg.le (le_min (hs x) hg.le)
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) (hs x),ht]
  have ht := sum_le_sum (s:=univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (hpw x) (hp x))
  simp only [mul_add, mul_left_comm (p _) (20036*G) _, mul_left_comm (p _) (20036^2*G) _,
    sum_add_distrib, ← mul_sum,h₁] at ht
  apply le_of_mul_le_mul_left _ hg
  unfold truncated
  linarith only [ht,h₂,mul_le_mul_of_nonneg_right hL hL₀]

theorem adapt (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hs : ∀ x, 0 ≤ S x)
    (hk : 1 < K) (ha : 0 < a) (ha₁ : a*log K ≤ K)
    (hg : 0 < G) (hg₁ : G ≤ K)
    (hL : L ≤ 10000*G) (hbudget : 1000000*K ≤ L*log K)
    (h₁ : ∑ x, p x * S x = L)
    (h₂ : ∑ x, p x * S x ^ 2 ≤ L^2+18*L*G) :
    ∃ t, a ≤ t ∧ t ≤ G ∧ log (K/t) ≤ hit p S t * log K := by
  by_contra! hall
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (G/a) (by norm_num : (1:ℝ) < 2)
  have hb := integrate_small_tails hp hp₁ hk ha hg₁ (fun t ht hu => (hall t ht hu).le)
    n hg le_rfl ((div_lt_iff₀ ha).mp hn).le
  have hi := mul_le_mul_of_nonneg_right
    (truncation_moment hp hs hg hL h₁ h₂) (log_pos hk).le
  have hj := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (by positivity : 0 < K/G)) hg.le
  rw [sub_mul,div_mul_cancel₀ _ hg.ne'] at hj
  linarith only [hbudget,hk,ha₁,hi,hj,hb,hg₁]

def bill (p S : X → ℝ) (G t : ℝ) : ℝ :=
  (⌈t/G⌉₊:ℝ) * ∑ x with S x < t, p x

theorem unit_bill (hp₁ : ∑ x, p x = 1)
    (hg : 0 < G) (ht : 0 < r) (hu : r ≤ G) :
    bill p S G r = 1 - hit p S r := by
  have h₀ := Nat.ceil_pos.mpr (show 0 < r/G by positivity)
  have h₁ : ⌈r/G⌉₊ ≤ 1 := Nat.ceil_le.mpr (by
    rw [Nat.cast_one]
    exact (div_le_one hg).mpr hu)
  have ha := sum_filter_add_sum_filter_not univ (fun x => r ≤ S x) p
  simp only [not_le,hp₁] at ha
  unfold bill hit
  rw [show ⌈r/G⌉₊ = 1 by omega, Nat.cast_one, one_mul]
  linarith only [ha]

theorem large_batch (z : ℝ) (hz : 34 ≤ z) :
    (1+144*z)*exp (-z) ≤ 1/2 := by
  rw [exp_neg,← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have hb := pow_div_factorial_le_exp z (by linarith) 4
  norm_num [Nat.factorial] at hb
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 34) hz 3
  linarith only [hb,hz,mul_le_mul_of_nonneg_right hc (show 0 ≤ z by linarith)]

theorem logarithmic_cost (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hs : ∀ x, 0 ≤ S x)
    (hk : 1 < K) (ha : 0 < a) (ha₁ : a*log K ≤ K) (ha₂ : a ≤ K)
    (hg : 0 < G) (hbudget : 1000000*K ≤ L*log K)
    (hl₀ : a ≤ L/2) (hl₁ : L/2 ≤ K) (hl₂ : log K/2 ≤ log (L/2))
    (h₁ : ∑ x, p x * S x = L)
    (h₂ : ∑ x, p x * S x ^ 2 ≤ L^2+18*L*G)
    (htail : ∑ x with S x < L/2, p x ≤ exp (-(L/(288*G)))) :
    ∃ t, a ≤ t ∧ t ≤ K ∧ bill p S G t * log K ≤ log t := by
  have hK := log_pos hk
  have hL : 0 < L := by linarith only [ha,hl₀]
  rcases le_total K G with h|h
  · refine ⟨K, ha₂, le_rfl, ?_⟩
    rw [unit_bill hp₁ hg (by linarith) h]
    have hh : 0 ≤ hit p S K := sum_nonneg (fun i _ => hp i)
    linarith only [mul_nonneg hh hK.le]
  rcases le_total L (10000*G) with hl|hl
  · obtain ⟨t,ht,hu,hv⟩ := adapt hp hp₁ hs hk ha ha₁ hg h hl hbudget h₁ h₂
    refine ⟨t,ht,hu.trans h,?_⟩
    have ht' := ha.trans_le ht
    rw [unit_bill hp₁ hg ht' hu]
    rw [log_div (by linarith) ht'.ne'] at hv
    linarith only [hv]
  refine ⟨L/2, hl₀, hl₁, ?_⟩
  let z := L/(288*G)
  have hz : 34 ≤ z := (le_div_iff₀ (by positivity : 0 < 288*G)).mpr (by linarith)
  have hd := Nat.ceil_lt_add_one (by positivity : 0 ≤ L/2/G)
  rw [show L/2/G+1 = 1+144*z by unfold z; ring] at hd
  have he := (mul_le_mul hd.le htail (sum_nonneg (fun i _ => hp i))
    (by linarith : 0 ≤ 1+144*z)).trans (large_batch z hz)
  unfold bill
  linarith only [hl₂,mul_le_mul_of_nonneg_right he hK.le]

end
end WeightBlocks.Deadline
