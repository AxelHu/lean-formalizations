import BZStopped

/-! # From finite gluing to the sharp two-rate constraints -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {N : ℕ} {t H : ℕ → ℝ} {k : ℝ → ℝ} {i j : ℕ}

variable {a r b : ℝ}

def deadline (t H : ℕ → ℝ) (N : ℕ) (k : ℝ → ℝ) (a : ℝ) (i : ℕ) :=
  let v := endpoint t H N i
  paid a v (k v)

theorem next_deadline
    (rate : 1-a = r*(1-b)) (ha : 0 < a) (hr : 0 < r) (cap : r ≤ 1) (hb : 0 ≤ b)
    (hh : H 0 = 0) (cost : ∀ j ≤ N, H j ≤ t j)
    (sorted : Monotone H) (hi : H i < H (i+1)) (glue : Glue t H N k)
    (inc : Monotone k) (slow : ∀ u v, 0 ≤ u → u ≤ v → k v-k u ≤ v-u)
    (lo : ∀ v, 0 ≤ v → (1-a)*v ≤ k v) (up : ∀ v, 0 ≤ v → k v ≤ r*v)
    (hn : i < N) :
    deadline t H N k a (i+1) ≤ t (i+1) ∧
    deadline t H N k a i < deadline t H N k a (i+1) ∧
    H (i+1)-H i ≤ limitLength a b (deadline t H N k a i) (deadline t H N k a (i+1)) := by
  have h0 : 0 ≤ H i := hh ▸ sorted (Nat.zero_le i)
  have h1 : 0 ≤ H (i+1) := h0.trans hi.le
  have hlo := lo _ (endpoint_nonneg h1 cost hn)
  have hnon := endpoint_nonneg h0 cost hn.le
  have hnext := endpoint_next t H hn
  have hl := slow _ _ hnon hnext
  have hu := up _ (hnon.trans hnext)
  have eq := stopped h0 hi.le sorted cost glue inc hn
  have ed : endpoint t H N (i+1) - (H (i+1) - H i) = beginning t H N i := by
    unfold endpoint beginning
    ring
  have z := reprice (x := k (endpoint t H N i)) (u := endpoint t H N i)
    rate ha hr cap hb (sub_pos.mpr hi) hlo (by rw [ed,eq]; exact hu) (by linarith)
  exact ⟨z.1.trans (endpoint_le t H hn),z.2⟩

theorem two_rate_partition
    (rate : 1-a = r*(1-b)) (ha : 0 < a) (hr : 0 < r) (cap : r ≤ 1) (hb : 0 ≤ b)
    (ht : t 0 = 0) (hh : H 0 = 0) (cost : ∀ j ≤ N, H j ≤ t j)
    (sorted : Monotone H) (pos : ∀ i < N, H i < H (i+1)) (glue : Glue t H N k)
    (inc : Monotone k) (slow : ∀ u v, 0 ≤ u → u ≤ v → k v-k u ≤ v-u)
    (lo : ∀ v, 0 ≤ v → (1-a)*v ≤ k v) (up : ∀ v, 0 ≤ v → k v ≤ r*v) :
    ∃ d : ℕ → ℝ, d 0 = 0 ∧ ∀ i < N,
      d (i+1) ≤ t (i+1) ∧ d i < d (i+1) ∧
      H (i+1)-H i ≤ limitLength a b (d i) (d (i+1)) := by
  refine ⟨deadline t H N k a,?_,fun i hi =>
    next_deadline rate ha hr cap hb hh cost sorted (pos i hi) glue inc slow lo up hi⟩
  have eq : k 0 = 0 := by linarith [lo 0 le_rfl, up 0 le_rfl]
  simp [deadline,endpoint_zero ht hh cost,eq,paid]

end BoxRank
