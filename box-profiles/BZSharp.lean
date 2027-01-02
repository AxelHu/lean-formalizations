import BZValue

/-! # Equality and the transition for the optimal rectangle -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

theorem contact {a m p l z : ℝ} (root : m-a^2 = (a-m)^2)
    (ha : 0 < a) (hr : z = (a-m)*l) (tangent : m*(z+l) = 2*p*a) :
    a*l+z = 2*p := by
  have h := congrArg (fun x : ℝ => x*l) root
  dsimp at h
  subst z
  apply mul_left_cancel₀ ha.ne'
  linarith only [h,tangent]

theorem exact_crossing {a m p l z w : ℝ} (root : m-a^2 = (a-m)^2)
    (ha : 0 < a) (hm : 0 ≤ m) (hl : 0 ≤ l) (hr : z = (a-m)*l)
    (tangent : m*(z+l) = 2*p*a) (hw : z+l ≤ w) :
    clippedArea p (a*(w-z)) z + upperValue p a m (z+l) z = upperValue p a m (z+l) w := by
  have h := contact root ha hr tangent
  have hp : p ≤ a*l := by linarith only [h,hr,mul_nonneg hm hl]
  have ht : threshold p z ≤ a*l := max_le hp (by linarith)
  have hk : a*l ≤ a*(w-z) := mul_le_mul_of_nonneg_left (by linarith) ha.le
  rw [linear_branch hw,upperValue,if_pos (le_add_of_nonneg_right hl),area_linear hk ht]
  linarith only [exact_free_step root hm hl hr h.le]

theorem capped_value {a m p c : ℝ} (hm : 0 < m) (tangent : m*c = 2*p*a)
    (hc : c ≤ 1) : upperValue p a m c 1 = p*a-p^2*a^2/m := by
  rw [linear_branch hc]
  apply mul_left_cancel₀ hm.ne'
  rw [mul_sub m (p*a), mul_div_cancel₀ _ hm.ne']
  have eq := congrArg (fun x : ℝ => x^2) tangent
  have eq' := congrArg (fun x : ℝ => x*(p*a)) tangent
  dsimp at eq eq'
  linarith only [eq,eq']

theorem partition_bound {a m p c : ℝ} (root : m-a^2 = (a-m)^2)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (N : ℕ) (w : ℕ → ℝ) (hw : ∀ i ≤ N, 0 ≤ w i) (hdec : ∀ i < N, w (i+1) ≤ w i) :
    (∑ i ∈ range N, clippedArea p (a*(w i-w (i+1))) (w (i+1))) +
       upperValue p a m c (w N) ≤ upperValue p a m c (w 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc]
    refine (add_le_add le_rfl (clipped_step root hm ha hp (hw (n+1) le_rfl)
      (hdec n (Nat.lt_succ_self n)))).trans ?_
    exact ih (fun i hi => hw i (by omega)) (fun i hi => hdec i (by omega))

end BoxRank
