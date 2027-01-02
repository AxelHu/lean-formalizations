import WHWeight

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight
variable (w : Weight)

/-- Replace each quotient by its minimum with z, before multiplying. -/
def capProduct (z : ℝ) (k : ℕ) : ℝ := ∏ j ∈ range k, min (w.u j) z

lemma cap_pos {z : ℝ} (hz : 0 < z) (k : ℕ) : 0 < w.capProduct z k :=
  prod_pos (fun i _ => lt_min (w.positive i) hz)

lemma cap_shape (z : ℝ) (k : ℕ) :
    ∃ i ≤ k, w.capProduct z k = w.M i * z^(k-i) := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp [capProduct]⟩
  | succ k ih =>
    rcases le_total (w.u k) z with hu|hu
    · refine ⟨k+1, le_rfl, ?_⟩
      rw [Nat.sub_self, pow_zero, mul_one]
      refine prod_congr rfl fun j hj => ?_
      exact min_eq_left ((w.mono (Nat.le_of_lt_succ (mem_range.mp hj))).trans hu)
    obtain ⟨i, hi, he⟩ := ih
    refine ⟨i, by omega, ?_⟩
    unfold capProduct at *
    rw [prod_range_succ, min_eq_right hu, he, show k+1-i = k-i+1 by omega,
      pow_succ, mul_assoc]

lemma cap_compare {z : ℝ} (hz : 0 < z) {i k : ℕ} (hi : i ≤ k) :
    w.capProduct z k ≤ w.M i * z^(k-i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left, capProduct, prod_range_add]
  have h1 : w.capProduct z i ≤ w.M i :=
    prod_le_prod (fun j _ => (lt_min (w.positive j) hz).le)
      (fun _ _ => min_le_left _ _)
  have h2 : (∏ j ∈ range r, min (w.u (i+j)) z) ≤ z^r := by
    calc
      _ ≤ ∏ _ ∈ range r, z :=
        prod_le_prod (fun j _ => (lt_min (w.positive (i+j)) hz).le)
          (fun _ _ => min_le_right _ _)
      _ = _ := by rw [prod_const, card_range]
  exact mul_le_mul h1 h2
    (prod_nonneg fun j _ => (lt_min (w.positive _) hz).le) (w.M_pos i).le

def level (k : ℕ) : ℝ := (k:ℝ) / w.R (k-1)

lemma level_pos {k : ℕ} (hk : 0 < k) : 0 < w.level k :=
  div_pos (by positivity) (w.R_pos _)

/-- Identity for L including the option i = k. -/
theorem L_product (k : ℕ) : w.L k = w.capProduct (w.level k) k := by
  rcases k.eq_zero_or_pos with hk | hk
  · simp [hk,L,least,capProduct]
  refine le_antisymm ?_ (le_least (fun _ hi => w.cap_compare (w.level_pos hk) hi))
  obtain ⟨i,hi,h⟩ := w.cap_shape (w.level k) k
  rw [h]
  exact w.L_le k hi

/-- The minimum in (3.1) of arXiv:2010.00103v2, s = 1, k > 0. -/
def untruncated (k : ℕ) : ℝ :=
  least (k-1) fun i => w.M i * w.level k ^ (k-i)

theorem endpoint_comparison {k : ℕ} (hk : 0 < k) :
    w.L k ≤ w.untruncated k ∧ w.untruncated k ≤ k * w.L k := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨le_least fun i hi => w.L_le k (by omega), ?_⟩
  obtain ⟨i,hi,he⟩ := least_spec k (fun j => w.M j * w.level k ^ (k-j))
  change w.L k = w.M i * w.level k ^ (k-i) at he
  by_cases heq : i = k
  · subst i
    rw [Nat.sub_self, pow_zero, mul_one] at he
    rw [he]
    have hu : 1/w.u (k-1) ≤ w.R (k-1) := by
      rw [w.R_decomp (k-1)]
      exact le_add_of_nonneg_right (w.R_pos _).le
    have hc : w.level k ≤ (k:ℝ) * w.u (k-1) := by
      have h1 := (div_le_iff₀ (w.positive _)).mp hu
      unfold level
      rw [div_le_iff₀ (w.R_pos _)]
      exact (le_mul_of_one_le_right (Nat.cast_nonneg k) h1).trans_eq (by ring)
    apply (least_le (k := k-1) (le_refl (k-1))
      (fun i => w.M i * w.level k ^ (k-i))).trans
    rw [show k-(k-1) = 1 by omega, pow_one]
    apply (mul_le_mul_of_nonneg_left hc (w.M_pos _).le).trans_eq
    have he' := w.M_succ (k-1)
    rw [Nat.sub_add_cancel hk] at he'
    rw [he']
    ring
  have hle : w.untruncated k ≤ w.L k := by
    rw [he]
    exact least_le (show i ≤ k-1 by omega) _
  exact hle.trans (le_mul_of_one_le_left (w.L_pos _).le hk1)

end Weight

end MixedWhitney
