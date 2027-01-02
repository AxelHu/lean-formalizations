import LWDilation
import LWProjection

/-!
Continuation of the negative half of an exponential in the test space, at the
expense of a single integrated charge.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Join

open Real
open scoped ContDiff
namespace Exponentials

variable {χ : ℝ → ℝ} {ξ x r D : ℝ} {d : ℕ → ℝ}

/-- Keep the decaying half of the exponential unchanged. -/
def join (ξ : ℝ) (χ : ℝ → ℝ) (x : ℝ) :=
  if x ≤ 0 then model ξ 0 x else model ξ 0 x * χ x

lemma join_left (hm : Mask r D d χ) (hr : 0 < r) (ξ : ℝ) (hx : x ≤ 0) :
    join ξ χ =ᶠ[𝓝 x] model ξ 0 := by
  have hh := hx.trans_lt (by positivity : 0 < r/4)
  filter_upwards [Iio_mem_nhds hh] with y hy
  rw [join]
  split
  · rfl
  · rename_i h
    rw [hm.plateau y (by rw [abs_of_pos (lt_of_not_ge h)];exact le_of_lt hy),mul_one]

lemma join_right (ξ : ℝ) (χ : ℝ → ℝ) (hx : 0 < x) :
    join ξ χ =ᶠ[𝓝 x] model ξ 0 * χ := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [join,if_neg (not_le.mpr hy),Pi.mul_apply]

lemma join_out (hm : Mask r D d χ) (hr : 0 < r) (ξ : ℝ) (hx : r < x) :
    join ξ χ =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have h : r < y := hy
  rw [join,if_neg (not_le.mpr (hr.trans h)),hm.outside y (h.le.trans (le_abs_self _)),mul_zero]

lemma join_smooth (hm : Mask r D d χ) (hr : 0 < r) (ξ : ℝ) :
    ContDiff ℝ ∞ (join ξ χ) := by
  have hs := (rows_smooth (model_diff ξ)).1
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases le_or_gt x 0 with hx|hx
  · exact hs.contDiffAt.congr_of_eventuallyEq (join_left hm hr ξ hx)
  exact (hs.mul hm.smooth).contDiffAt.congr_of_eventuallyEq (join_right ξ χ hx)

lemma join_jet (hm : Mask r D d χ) (hr : 0 < r) (ξ : ℝ) (j : ℕ) :
    iteratedDeriv j (join ξ χ) 0 = ξ^j := by
  rw [(join_left hm hr ξ le_rfl).iteratedDeriv_eq j,(rows_smooth (model_diff ξ)).2]
  simp [model]

lemma join_value (ξ : ℝ) (χ : ℝ → ℝ) (hx : x ≤ 0) :
    join ξ χ x = exp (ξ*x) := by simp [join,hx,model]

end Exponentials

end Join

section JoinCost

open Real
open scoped ContDiff
namespace Exponentials
variable {w : Weight} {χ : ℝ → ℝ} {d : ℕ → ℝ} {ξ x r b A : ℝ}

lemma priced_product (hm : Mask r 2 d χ) (hξ : 0 < ξ) (hb : 0 < b) (hA : 1 ≤ A)
    (hd : ∀ k, (∏ i ∈ range k, 1/d i) ≤ A*b^k*price w (ξ/b) k)
    (hx : x ≤ r) (j : ℕ) :
    |iteratedDeriv j (model ξ 0 * χ) x| ≤
      A*exp (ξ*r)*(33*b)^j*price w (ξ/b) j := by
  obtain ⟨hs,he⟩ := rows_smooth (model_diff ξ)
  have hAp := zero_lt_one.trans_le hA
  have hq := price_pos w (ξ/b) j
  have hc (i : ℕ) : |iteratedDeriv i χ x| ≤ A*(32*b)^i*price w (ξ/b) i := by
    apply (hm.cost i x).trans
    apply (mul_le_mul_of_nonneg_left (hd i) (by positivity : 0 ≤ (16*2:ℝ)^i)).trans_eq
    rw [show (16*2:ℝ) = 32 by norm_num, mul_pow]
    ring
  rw [iteratedDeriv_mul (smooth_at hs j x) (smooth_at hm.smooth j x)]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [show 33*b = b+32*b by ring,add_pow,mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  have hij := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [he,model,abs_mul,abs_mul,Nat.abs_cast,abs_of_pos (by positivity)]
  calc
    _ ≤ (j.choose i:ℝ)*(ξ^i*exp (ξ*r))*(A*(32*b)^(j-i)*price w (ξ/b) (j-i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hξ.le)) (by positivity))
        (by positivity)) (hc _) (abs_nonneg _) (by positivity)
    _ = A*exp (ξ*r)*(b^i*(32*b)^(j-i)*(j.choose i:ℝ)) *
        ((ξ/b)^i*price w (ξ/b) (j-i)) := by rw [div_pow];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (price_shift w (div_pos hξ hb) hij) (by positivity)

theorem join_cost (hm : Mask r 2 d χ) (hr : 0 < r) (hξ : 0 < ξ) (hb : 0 < b)
    (hA : 1 ≤ A) (hd : ∀ k, (∏ i ∈ range k, 1/d i) ≤ A*b^k*price w (ξ/b) k) :
    LineBound w (join ξ χ) (33*b) (A*exp (ξ*r+w.omegaFn (ξ/b))) := by
  have hp := zero_lt_one.trans_le hA
  intro j x
  have huv := w.M_pos j
  rcases le_or_gt x 0 with hx|hx
  · rw [(join_left hm hr ξ hx).iteratedDeriv_eq j,(rows_smooth (model_diff ξ)).2,model,
      abs_of_pos (by positivity)]
    apply (mul_le_of_le_one_right (by positivity : 0 ≤ ξ^j)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hξ.le hx))).trans
    apply (wave_cost w hb hξ j).trans
    gcongr
    · apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le hA)
      exact exp_le_exp.mpr (le_add_of_nonneg_left (by positivity))
    · linarith
  rcases le_or_gt x r with hy|hy
  · rw [(join_right ξ χ hx).iteratedDeriv_eq j]
    apply (priced_product hm hξ hb hA hd hy j).trans
    apply (mul_le_mul_of_nonneg_left (price_omega w (div_pos hξ hb) j)
      (by positivity : 0 ≤ A*exp (ξ*r)*(33*b)^j)).trans_eq
    rw [exp_add]; ring
  rw [(join_out hm hr ξ hy).iteratedDeriv_eq j,iteratedDeriv_const,ite_self,abs_zero]
  positivity

end Exponentials

end JoinCost

section Lengths

open Real
namespace Exponentials

variable (w : Weight) {b ξ : ℝ} {d : ℕ → ℝ}

def widths (w : Weight) (ξ b : ℝ) (i : ℕ) := 1/(b * max (w.u i) (ξ/b))

lemma widths_pos (ξ : ℝ) (hb : 0 < b) (i : ℕ) : 0 < widths w ξ b i := by
  unfold widths
  have := w.positive i
  positivity

lemma widths_sum (hξ : 0 < ξ) (hb : 0 < b) :
    HasSum (widths w ξ b) (excess w (ξ/b)/ξ) := by
  rw [div_eq_mul_one_div]
  apply ((excess_series w (div_pos hξ hb)).mul_right (1/ξ)).congr_fun
  intro i
  have hu := w.positive i
  unfold widths
  rcases le_total (w.u i) (ξ/b) with h|h
  · rw [max_eq_right h,min_eq_left ((one_le_div hu).mpr h)]
    field_simp
  · rw [max_eq_left h,min_eq_right ((div_le_one hu).mpr h)]
    field_simp

lemma widths_price (ξ : ℝ) (hb : 0 < b)
    (hd : ∀ i, widths w ξ b i ≤ d i) (k : ℕ) :
    (∏ i ∈ range k, 1/d i) ≤ 1*b^k*price w (ξ/b) k := by
  calc
    _ ≤ ∏ i ∈ range k, b*max (w.u i) (ξ/b) := by
      apply Finset.prod_le_prod
      · exact fun i _ => (one_div_pos.mpr ((widths_pos w ξ hb i).trans_le (hd i))).le
      intro i _
      apply (one_div_le_one_div_of_le (widths_pos w ξ hb i) (hd i)).trans_eq
      simp [widths]
    _ = _ := by rw [prod_mul_distrib,prod_const,card_range,one_mul,price]

end Exponentials

end Lengths

section TestSupply

open Real
namespace Exponentials

variable {b ξ r : ℝ} {l d : ℕ → ℝ} {m : ℕ → Weight} {χ : ℝ → ℝ}

lemma join_core (h : Mask r 2 d χ) (hr : 0 < r) (hl : Padding m l)
    (hd : ∀ i, r*l i ≤ d i) (hξ : 0 < ξ) : Core m (join ξ χ) := by
  apply Core.of_global (join_smooth h hr ξ)
  intro k s hs
  let b := s/33
  have hb : 0 < b := by unfold b; positivity
  have hp (i) : 0 < d i := (mul_pos hr (hl.pos _)).trans_le (hd i)
  obtain ⟨A,hA,ha⟩ := eventual_price hp hb (hl.control hr hd k hb) (ξ/b)
  have hAp := zero_lt_one.trans_le hA
  refine ⟨A*exp (ξ*r+(m k).omegaFn (ξ/b)), mul_pos hAp (exp_pos _),?_⟩
  rw [show s = 33*b by unfold b;ring]
  exact join_cost h hr hξ hb hA ha

/-- In the common Beurling test space one can continue the negative half
of a real exponential at any chosen input step, at a cost of one κ. -/
theorem supply (m : ℕ → Weight) (w : Weight) (hξ : 0 < ξ) (hb : 0 < b) :
    ∃ f, Core m f ∧ (∀ j, jet f j = ξ^j) ∧
      (∀ x : ℝ, x ≤ 0 → f x = exp (ξ*x)) ∧
      LineBound w f (33*b) (exp (w.K (ξ/b))) := by
  let r := excess w (ξ/b)/ξ
  have hr := div_pos (excess_positive w (div_pos hξ hb)) hξ
  have ht : HasSum (widths w ξ b) r := widths_sum w hξ hb
  obtain ⟨l,hl⟩ := padding m
  let d (i : ℕ) := widths w ξ b i + r*l i
  have hd (i : ℕ) : widths w ξ b i ≤ d i := le_add_of_nonneg_right (mul_pos hr (hl.pos _)).le
  have hw (i : ℕ) : r*l i ≤ d i := le_add_of_nonneg_left (widths_pos w ξ hb i).le
  have hdp (i : ℕ) : 0 < d i := (mul_pos hr (hl.pos _)).trans_le (hw i)
  have hs : Summable d := ht.summable.add (hl.sum.mul_left r)
  have hc : (∑' i, d i) ≤ 2*r := by
    unfold d
    rw [ht.summable.tsum_add (hl.sum.mul_left r),ht.tsum_eq,tsum_mul_left]
    linarith only [mul_le_mul_of_nonneg_left hl.cost hr.le]
  obtain ⟨χ,hχ⟩ := Box.make hr (by norm_num : (0:ℝ)<2) hdp hs hc
  refine ⟨join ξ χ,join_core hχ hr hl hw hξ,join_jet hχ hr ξ,fun x => join_value ξ χ,?_⟩
  have hh := join_cost hχ hr hξ hb le_rfl (widths_price w ξ hb hd)
  rw [show ξ*r + w.omegaFn (ξ/b) = w.K (ξ/b) by
    unfold r; rw [mul_div_cancel₀ _ hξ.ne',excess,sub_add_cancel],one_mul] at hh
  exact hh

end Exponentials

end TestSupply

end MixedWhitney.Linear
