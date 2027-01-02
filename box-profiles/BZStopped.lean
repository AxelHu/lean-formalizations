import BZDeadline

/-! # Forcing information to be constant on the rescheduled intervals -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {N : ℕ} {t H : ℕ → ℝ} {k : ℝ → ℝ} {i j : ℕ}

/-- The prefix form of the finite gluing inequality.  H j is the
cumulative length of the first j selected simplices. -/
def Glue (t H : ℕ → ℝ) (N : ℕ) (k : ℝ → ℝ) : Prop :=
  ∀ i j, i < j → j ≤ N → ∀ u, 0 ≤ u →
    (∀ m, i < m → m ≤ j → u + (H m-H i) ≤ t m) →
    k (t j)-k u ≤ t j-u-(H j-H i)

theorem endpoint_nonneg (h0 : 0 ≤ H i) (cost : ∀ j ≤ N, H j ≤ t j) (hi : i ≤ N) :
    0 ≤ endpoint t H N i := by
  obtain ⟨j,_,hj,e⟩ := (slack_spec t H hi).1
  unfold endpoint
  linarith [cost j hj]

theorem stopped (h0 : 0 ≤ H i) (hi : H i ≤ H (i+1)) (sorted : Monotone H)
    (cost : ∀ j ≤ N, H j ≤ t j) (glue : Glue t H N k) (inc : Monotone k)
    (hn : i < N) :
    k (endpoint t H N (i+1)) = k (beginning t H N i) := by
  have hm := slack_spec t H (show i+1 ≤ N from hn)
  obtain ⟨j,hj,hN,e⟩ := hm.1
  have h1 : 0 ≤ beginning t H N i := by
    unfold beginning
    linarith [cost j hN]
  have bud (m : ℕ) (hm' : i < m) (h : m ≤ j) :
      beginning t H N i + (H m-H i) ≤ t m := by
    unfold beginning
    linarith [hm.2 m hm' (h.trans hN)]
  have halt := glue i j hj hN _ h1 bud
  have h2 : endpoint t H N (i+1) ≤ t j := by
    unfold endpoint
    linarith [sorted hj]
  have h3 : beginning t H N i ≤ endpoint t H N (i+1) := add_le_add hi le_rfl
  apply le_antisymm _ (inc h3)
  refine (inc h2).trans ?_
  have eq : t j-beginning t H N i-(H j-H i) = 0 := by
    unfold beginning
    linarith
  linarith

end BoxRank
