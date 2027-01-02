import BZClockStep

/-! # Packing the stopped intervals as late as possible -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {N : ℕ} {t H : ℕ → ℝ} {k : ℝ → ℝ} {i j : ℕ}

def MinimumAfter (t H : ℕ → ℝ) (N i : ℕ) (z : ℝ) : Prop :=
  (∃ j, i ≤ j ∧ j ≤ N ∧ z = t j-H j) ∧
    ∀ j, i ≤ j → j ≤ N → z ≤ t j-H j

theorem minimum_exists (t H : ℕ → ℝ) (hn : i ≤ N) :
    ∃ z, MinimumAfter t H N i z := by
  let A := (range (N+1)).filter (i ≤ ·)
  have ha (j : ℕ) : j ∈ A ↔ i ≤ j ∧ j ≤ N := by
    simp only [A,mem_filter,mem_range]
    omega
  obtain ⟨j,hj,h⟩ := exists_min_image A (fun u => t u-H u)
    ⟨i,(ha i).mpr ⟨le_rfl,hn⟩⟩
  exact ⟨t j-H j,⟨j,((ha j).mp hj).1,((ha j).mp hj).2,rfl⟩,
    fun l hl hr => h l ((ha l).mpr ⟨hl,hr⟩)⟩

def slack (t H : ℕ → ℝ) (N i : ℕ) : ℝ :=
  if h : i ≤ N then (minimum_exists t H h).choose else 0

theorem slack_spec (t H : ℕ → ℝ) (hn : i ≤ N) :
    MinimumAfter t H N i (slack t H N i) := by
  rw [slack, dif_pos hn]
  exact (minimum_exists t H hn).choose_spec

theorem slack_le (t H : ℕ → ℝ) (h : i ≤ j) (hn : j ≤ N) :
    slack t H N i ≤ slack t H N j := by
  obtain ⟨l,hl,hl',e⟩ := (slack_spec t H hn).1
  rw [e]
  exact (slack_spec t H (h.trans hn)).2 l (h.trans hl) hl'

def endpoint (t H : ℕ → ℝ) (N i : ℕ) := H i + slack t H N i

def beginning (t H : ℕ → ℝ) (N i : ℕ) := H i + slack t H N (i+1)

theorem endpoint_le (t H : ℕ → ℝ) (hn : i ≤ N) :
    endpoint t H N i ≤ t i := by
  unfold endpoint
  linarith [(slack_spec t H hn).2 i le_rfl hn]

theorem endpoint_next (t H : ℕ → ℝ) (hn : i < N) :
    endpoint t H N i ≤ beginning t H N i := by
  exact add_le_add le_rfl (slack_le t H (Nat.le_succ i) hn)

theorem endpoint_zero (ht : t 0 = 0) (hh : H 0 = 0)
    (cost : ∀ j ≤ N, H j ≤ t j) : endpoint t H N 0 = 0 := by
  have upper := endpoint_le t H (Nat.zero_le N)
  obtain ⟨j,_,hj,e⟩ := (slack_spec t H (Nat.zero_le N)).1
  unfold endpoint at *
  linarith [cost j hj]

end BoxRank
