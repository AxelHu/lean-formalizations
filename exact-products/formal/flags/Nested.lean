import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Two depths in a transverse collision. The letters indexed by i are the
distinct products. The rows of C contain the original joint masses of
a word and a coarse cell. Rows of A and B are retained joint masses at
the fine depth, after restriction to two separated families.
-/

noncomputable section
namespace FlagRecovery.Nested

open Finset Real

variable {I Q K : Type*} [Fintype I] [Fintype Q] [Fintype K] [DecidableEq Q]

def children (g : K → Q) (q : Q) := univ.filter (fun k => g k = q)

omit [Fintype I] [Fintype K] [Fintype Q] [DecidableEq Q] in
/-- A coarse lower bound is required only when the retained mass is
nonzero. In particular there is no division by a possibly zero cell mass. -/
theorem envelope (g : K → Q) (p : I → ℝ) (C : I → Q → ℝ) (A : I → K → ℝ)
    {R F : ℝ} (fp : 0 ≤ F)
    (coarse : ∀ i k, A i k ≠ 0 → p i ≤ R * C i (g k))
    (fine : ∀ i k, A i k ≤ p i * F)
    {i : I} {k : K} {q : Q} (hit : A i k ≠ 0) (parent : g k = q) :
    A i k ≤ (R*F) * C i q := by
  rw [← parent]
  exact ((fine i k).trans (mul_le_mul_of_nonneg_right (coarse i k hit) fp)).trans_eq
    (by ring)

variable (g : K → Q) (C : I → Q → ℝ) (A B : I → K → ℝ)

omit [Fintype I] [Fintype Q] in
/-- Pair estimate at one coarse cell, with arbitrary allowed overlap of
the two supports in the fine grid. -/
theorem pair {V T : ℝ} (cp : ∀ i q, 0 ≤ C i q)
    (ap : ∀ i k, 0 ≤ A i k) (bp : ∀ i k, 0 ≤ B i k)
    (ha : ∀ i k, A i k ≠ 0 → A i k ≤ V * C i (g k))
    (hb : ∀ i k, B i k ≠ 0 → B i k ≤ V * C i (g k))
    (q : Q) (i j : I)
    (cross : (((children g q).filter (fun k => A i k * B j k ≠ 0)).card : ℝ) ≤ T) :
    ∑ k ∈ children g q, A i k * B j k ≤ T * (V^2 * C i q * C j q) := by
  let S := (children g q).filter (fun k => A i k * B j k ≠ 0)
  have each (k : K) (h : k ∈ S) : A i k * B j k ≤ V^2 * C i q * C j q := by
    obtain ⟨hk,hn⟩ := mem_filter.mp h
    have eq := (mem_filter.mp hk).2
    have haa := ha i k (left_ne_zero_of_mul hn)
    have hbb := hb j k (right_ne_zero_of_mul hn)
    rw [eq] at haa hbb
    exact (mul_le_mul haa hbb (bp j k) ((ap i k).trans haa)).trans_eq (by ring)
  have total := sum_le_card_nsmul S (fun k => A i k * B j k) _ each
  rw [nsmul_eq_mul] at total
  rw [← sum_filter_ne_zero]
  exact total.trans (mul_le_mul_of_nonneg_right cross
    (mul_nonneg (mul_nonneg (sq_nonneg V) (cp i q)) (cp j q)))

/-- Aggregation over all word pairs and then over the parent partition.
The bound is on the original probability scale. -/
theorem collision {V T U : ℝ} (tp : 0 ≤ T) (up : 0 ≤ U)
    (cp : ∀ i q, 0 ≤ C i q) (ap : ∀ i k, 0 ≤ A i k) (bp : ∀ i k, 0 ≤ B i k)
    (ha : ∀ i k, A i k ≠ 0 → A i k ≤ V * C i (g k))
    (hb : ∀ i k, B i k ≠ 0 → B i k ≤ V * C i (g k))
    (cross : ∀ q i j, (((children g q).filter (fun k => A i k * B j k ≠ 0)).card : ℝ) ≤ T)
    (mass : ∀ q, ∑ i, C i q ≤ U) (total : ∑ q, ∑ i, C i q ≤ 1) :
    ∑ k, (∑ i, A i k) * (∑ j, B j k) ≤ T * V^2 * U := by
  have localBound (q : Q) :
      ∑ k ∈ children g q, (∑ i, A i k) * (∑ j, B j k) ≤
        T * V^2 * U * ∑ i, C i q := by
    calc
      _ = ∑ i, ∑ j, ∑ k ∈ children g q, A i k * B j k := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ i, ∑ j, T * (V^2 * C i q * C j q) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          pair g C A B cp ap bp ha hb q i j (cross q i j)
      _ = T * V^2 * (∑ i, C i q) * ∑ i, C i q := by
        simp_rw [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mass q) (by positivity))
        (sum_nonneg fun i _ => cp i q)
  rw [← Finset.sum_fiberwise univ g]
  refine (sum_le_sum (fun q _ => localBound q)).trans ?_
  rw [← Finset.mul_sum]
  simpa using mul_le_mul_of_nonneg_left total (show 0 ≤ T * V^2 * U by positivity)

/-- The explicit cost of nonzero common mass. The transverse count may
be larger than one, even exponentially so. -/
theorem two_depth (p : I → ℝ) (w : K → ℝ) {R F T U N : ℝ}
    (fp : 0 ≤ F) (tp : 0 ≤ T) (up : 0 ≤ U)
    (cp : ∀ i q, 0 ≤ C i q) (ap : ∀ i k, 0 ≤ A i k) (bp : ∀ i k, 0 ≤ B i k)
    (coarseA : ∀ i k, A i k ≠ 0 → p i ≤ R * C i (g k))
    (coarseB : ∀ i k, B i k ≠ 0 → p i ≤ R * C i (g k))
    (fineA : ∀ i k, A i k ≤ p i * F)
    (fineB : ∀ i k, B i k ≤ p i * F)
    (cross : ∀ q i j, (((children g q).filter (fun k => A i k * B j k ≠ 0)).card : ℝ) ≤ T)
    (mass : ∀ q, ∑ i, C i q ≤ U) (total : ∑ q, ∑ i, C i q ≤ 1)
    (cells : (Fintype.card K : ℝ) ≤ N) (wp : ∀ k, 0 ≤ w k)
    (left : ∀ k, w k ≤ ∑ i, A i k) (right : ∀ k, w k ≤ ∑ i, B i k) :
    (∑ k, w k)^2 ≤ N * (T * (R*F)^2 * U) := by
  have upper := collision g C A B tp up cp ap bp
    (fun _ _ hit => envelope g p C A fp coarseA fineA hit rfl)
    (fun _ _ hit => envelope g p C B fp coarseB fineB hit rfl) cross mass total
  have sq : ∑ k, w k ^ 2 ≤ T * (R*F)^2 * U := by
    refine le_trans (sum_le_sum fun k _ => ?_) upper
    rw [pow_two]
    exact mul_le_mul (left k) (right k) (wp k) ((wp k).trans (left k))
  have cs : (∑ k, w k)^2 ≤ (Fintype.card K : ℝ) * ∑ k, w k ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1 : ℝ)) w
  exact cs.trans (mul_le_mul cells sq (sum_nonneg fun k _ => sq_nonneg _)
    ((by positivity : 0 ≤ (Fintype.card K : ℝ)).trans cells))

/-- In natural logarithmic units E bounds the slack of each of the five
inputs. Exponential losses can be tolerated up to one seventh of the gap.
The value of L(b) cancels. -/
theorem margin (D m t b L E : ℝ) :
    exp (D*t+E) * (exp ((m-2)*(t-b)+E) *
        (exp (L+E) * exp (-L-(m-1)*(t-b)+E))^2 * exp (-D*b+E)) =
      exp (-(m-D)*(t-b)+7*E) := by
  rw [pow_two]
  simp only [← Real.exp_add]
  congr 1
  ring

/-- If the original two laws have a common part w and the total deleted
mass is at most loss, the surviving common mass is at least w.total - loss.
No positive lower bound on the conditional retention at a word is used. -/
theorem after_deletion (w leftLoss rightLoss : K → ℝ)
    (weight : I → ℝ) (D m t b L E loss : ℝ)
    (cp : ∀ i q, 0 ≤ C i q) (ap : ∀ i k, 0 ≤ A i k) (bp : ∀ i k, 0 ≤ B i k)
    (coarseA : ∀ i k, A i k ≠ 0 → weight i ≤ exp (L+E) * C i (g k))
    (coarseB : ∀ i k, B i k ≠ 0 → weight i ≤ exp (L+E) * C i (g k))
    (fineA : ∀ i k, A i k ≤ weight i * exp (-L-(m-1)*(t-b)+E))
    (fineB : ∀ i k, B i k ≤ weight i * exp (-L-(m-1)*(t-b)+E))
    (cross : ∀ q i j, (((children g q).filter (fun k => A i k * B j k ≠ 0)).card : ℝ)
        ≤ exp ((m-2)*(t-b)+E))
    (mass : ∀ q, ∑ i, C i q ≤ exp (-D*b+E)) (total : ∑ q, ∑ i, C i q ≤ 1)
    (cells : (Fintype.card K : ℝ) ≤ exp (D*t+E))
    (left : ∀ k, w k ≤ (∑ i, A i k) + leftLoss k)
    (right : ∀ k, w k ≤ (∑ i, B i k) + rightLoss k)
    (lp : ∀ k, 0 ≤ leftLoss k) (rp : ∀ k, 0 ≤ rightLoss k)
    (lost : (∑ k, (leftLoss k + rightLoss k)) ≤ loss) :
    (max ((∑ k, w k) - loss) 0)^2 ≤ exp (-(m-D)*(t-b)+7*E) := by
  let r (k : K) := max (w k - (leftLoss k + rightLoss k)) 0
  have hleft (k : K) : r k ≤ ∑ i, A i k :=
    max_le (by linarith only [left k, rp k]) (sum_nonneg fun i _ => ap i k)
  have hright (k : K) : r k ≤ ∑ i, B i k :=
    max_le (by linarith only [right k, lp k]) (sum_nonneg fun i _ => bp i k)
  have hp (k : K) : 0 ≤ r k := le_max_right _ _
  have lo : max ((∑ k, w k) - loss) 0 ≤ ∑ k, r k := by
    apply max_le _ (sum_nonneg fun k _ => hp k)
    refine (sub_le_sub_left lost (∑ k, w k)).trans ?_
    rw [← sum_sub_distrib]
    exact sum_le_sum fun k _ => le_max_left _ _
  refine (pow_le_pow_left₀ (le_max_right _ _) lo 2).trans ?_
  rw [← margin D m t b L E]
  exact two_depth g C A B weight r (exp_pos _).le (exp_pos _).le (exp_pos _).le
    cp ap bp coarseA coarseB fineA fineB cross mass total cells hp hleft hright

end FlagRecovery.Nested
