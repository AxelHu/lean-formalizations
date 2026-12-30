import PredictorCost

/-! Conditional distributions below a node, with dummy zero-weight
children for padding. The only property of a finite tree used in the
chain rule is a bijection from the root and outgoing edges to the
nodes and leaves that identifies their masses. -/

noncomputable section
namespace FlagRecovery.Cap
open Finset Real

def bill (x : ℝ) := x * (-log x)

theorem bill_mul (x y : ℝ) :
    bill (x*y) = y * bill x + x * bill y := by
  unfold bill
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [log_mul hx hy]
  ring

variable {U D L : Type*} [Fintype U] [Fintype D] [Fintype L]

structure Tree (U D L : Type*) [Fintype D] where
  w : U → ℝ
  p : U → D → ℝ
  q : L → ℝ
  wp : ∀ u, 0 ≤ w u
  pos : ∀ u i, 0 ≤ p u i
  total : ∀ u, ∑ i, p u i = 1
  join : Option (U × D) ≃ (U ⊕ L)
  flow : ∀ a, Option.elim a 1 (fun e => w e.1 * p e.1 e.2) =
    Sum.elim w q (join a)

namespace Tree
variable (T : Tree U D L)

theorem conservation (f : ℝ → ℝ) :
    f 1 + (∑ u, ∑ i, f (T.w u * T.p u i)) =
      (∑ u, f (T.w u)) + ∑ x, f (T.q x) := by
  have h := Fintype.sum_equiv T.join
    (fun a => f (Option.elim a 1 (fun e => T.w e.1 * T.p e.1 e.2)))
    (fun b => f (Sum.elim T.w T.q b)) (fun a => congrArg f (T.flow a))
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_sum_type] at h
  exact h

theorem chain :
    entropy T.q = ∑ u, T.w u * entropy (T.p u) := by
  have h := T.conservation bill
  have row (u : U) :
      ∑ i, bill (T.w u * T.p u i) = bill (T.w u) + T.w u * entropy (T.p u) := by
    simp_rw [bill_mul]
    rw [sum_add_distrib, ← sum_mul, T.total, one_mul, ← mul_sum]
    rfl
  simp_rw [row] at h
  rw [sum_add_distrib, show bill 1 = 0 by simp [bill],zero_add] at h
  exact (add_left_cancel h).symm

omit [Fintype U] [Fintype L] in
theorem leaf (x : L) : 0 ≤ T.q x := by
  obtain ⟨a,ha⟩ := T.join.surjective (Sum.inr x)
  have he := T.flow a
  rw [ha] at he
  change _ = T.q x at he
  rw [← he]
  cases a with
  | none => exact zero_le_one
  | some e => exact mul_nonneg (T.wp _) (T.pos _ _)

theorem full : ∑ x, T.q x = 1 := by
  have h := T.conservation id
  simp only [id, ← mul_sum,T.total,mul_one] at h
  linarith only [h]

theorem light (E : Finset L) (f : ℝ) (small : ∀ x ∈ E, T.q x ≤ exp (-f)) :
    f * (∑ x ∈ E, T.q x) ≤ entropy T.q := by
  have le (x : L) : T.q x ≤ 1 := by
    rw [← T.full]
    exact single_le_sum (fun y _ => T.leaf y) (mem_univ x)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := E) (f := fun x => bill (T.q x)) ?_)
  · apply sum_le_sum
    intro x hx
    rcases (T.leaf x).eq_or_lt with z | pos
    · simp [bill,← z]
    have ht := log_le_log pos (small x hx)
    rw [log_exp] at ht
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht] : f ≤ -log (T.q x)) pos.le
  · intro x
    exact mul_nonneg (T.leaf x) (neg_nonneg.mpr (log_nonpos (T.leaf x) (le x)))

theorem bound (pred : U → D) (t : ℝ) :
    entropy T.q ≤ t * missed univ T.p T.w pred +
      (∑ u, T.w u) * (Fintype.card D * exp (-t)) := by
  rw [T.chain]
  exact price _ _ _ _ (fun u _ => T.wp u) (fun u _ => T.pos u) (fun u _ => T.total u) t

end Tree
end FlagRecovery.Cap
