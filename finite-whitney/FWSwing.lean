import FWEnvelope

noncomputable section
open Polynomial
namespace FiniteWhitney

/-- In the error term there is one more deletion than central factors.
A far factor must be deleted, even for arbitrary multiplicities. -/
theorem swing_deleted {a r : ℝ} (hr : 0 < r) (k : ℕ)
    {R L : Multiset ℝ} (hf : ∀ z ∈ R, r ≤ |a-z|)
    (hl : ∀ y ∈ L, |y-a| ≤ r) (hc : L.card = k+2) :
    DeletedBound (Multiset.replicate k a + R) L
      (2^R.card * allDist a R / r) := by
  intro T V he hT y hy
  have hy' := Multiset.count_pos.mp (Nat.zero_lt_of_lt hy)
  have ht : T.card = k+1 := by omega
  have hh := congrArg Multiset.card he
  simp only [Multiset.card_add, Multiset.card_replicate] at hh
  have hv : V.card ≤ R.card := by omega
  have hu := raised_after_delete (hl y hy') he
  rw [raised_replicate a hr.le, raised_actual hf, ht, pow_succ] at hu
  rw [le_div_iff₀ hr]
  apply le_of_mul_le_mul_left _ (pow_pos hr k)
  calc
    _ = (r^k * r) * allDist y V := by ring
    _ ≤ 2^V.card * (r^k * allDist a R) := hu
    _ ≤ 2^R.card * (r^k * allDist a R) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hv) (mul_nonneg (pow_nonneg hr.le _) (allDist_nonneg a R))
    _ = _ := by ring

theorem swing_divided {a r : ℝ} (hr : 0 < r) (k : ℕ)
    {R L : Multiset ℝ} (hf : ∀ z ∈ R, r ≤ |a-z|)
    (hl : ∀ y ∈ L, |y-a| ≤ r) (hc : L.card = k+2) :
    |divided L (rootPoly (Multiset.replicate k a + R))| ≤
      ((k+R.card).choose (k+1) : ℝ) * (2^R.card * allDist a R / r) := by
  have hh := divided_upper _ _ (div_nonneg (mul_nonneg (by positivity) (allDist_nonneg _ _))
    hr.le) (swing_deleted hr k hf hl hc)
  simpa only [Multiset.card_add, Multiset.card_replicate, hc, show k+2-1 = k+1 by omega]
    using hh


/-- A divided difference with a repeated central root and nearby
demand points reconstructs the value of the far product at the center.
The binomial coefficient arises by telescoping, without derivatives. -/
theorem near_error {a r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    {R T : Multiset ℝ} (hf : ∀ z ∈ R, r ≤ |a-z|)
    (ht : ∀ y ∈ T, |y-a| ≤ θ*r) :
    |divided (a ::ₘ T) (rootPoly (Multiset.replicate T.card a + R)) -
      (rootPoly R).eval a| ≤
      (((T.card+R.card).choose T.card : ℝ) - 1) * (2^R.card * allDist a R) * θ := by
  induction T using Multiset.induction_on with
  | empty => rw [divided_single]; simp
  | cons x T ih =>
    have h₁ := ih (fun y hy => ht y (Multiset.mem_cons.mpr (Or.inr hy)))
    have hx := ht x (Multiset.mem_cons_self ..)
    have hl : ∀ y ∈ x ::ₘ a ::ₘ T, |y-a| ≤ r := by
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact hx.trans (mul_le_of_le_one_left hr.le hθ')
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · simpa using hr.le
      exact (ht y (Multiset.mem_cons.mpr (Or.inr hy))).trans (mul_le_of_le_one_left hr.le hθ')
    have hsw := swing_divided hr T.card hf hl (by simp [Nat.add_assoc])
    have h₂ := mul_le_mul hx hsw (abs_nonneg _) (mul_nonneg hθ hr.le)
    rw [← abs_mul] at h₂
    rw [Multiset.card_cons, Multiset.replicate_succ, Multiset.cons_add,
      rootPoly_cons, Multiset.cons_swap, divided_step, add_sub_assoc,
      show T.card+1+R.card = T.card+R.card+1 by omega, Nat.choose_succ_succ, Nat.cast_add]
    refine (abs_add_le _ _).trans ((add_le_add h₂ h₁).trans ?_)
    apply le_of_eq
    field_simp
    ring

/-- Uniform lower bound with arbitrary repeated near and far roots. -/
theorem concentrated_lower {a r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    {R T : Multiset ℝ} (hf : ∀ z ∈ R, r ≤ |a-z|)
    (ht : ∀ y ∈ T, |y-a| ≤ θ*r)
    (hs : (((T.card+R.card).choose T.card : ℝ) - 1) * 2^R.card * θ ≤ 1/2) :
    allDist a R / 2 ≤
      |divided (a ::ₘ T) (rootPoly (Multiset.replicate T.card a + R))| := by
  have he := near_error hr hθ hθ' hf ht
  have hu := mul_le_mul_of_nonneg_right hs (allDist_nonneg a R)
  have hl := abs_sub_abs_le_abs_sub ((rootPoly R).eval a)
    (divided (a ::ₘ T) (rootPoly (Multiset.replicate T.card a + R)))
  rw [abs_eval_rootPoly, abs_sub_comm] at hl
  linarith


end FiniteWhitney
