import LSRound

/-! A common bound for all linear combinations of bounded length. -/
open Finset
open scoped Pointwise
noncomputable section
namespace LinearSums

theorem total_nonneg (as : List ℝ) : 0 ≤ totalSize as := by
  induction as with
  | nil => exact le_rfl
  | cons a as ih => exact add_nonneg (abs_nonneg a) ih

theorem total_mem {a : ℝ} {as : List ℝ} (h : a ∈ as) : |a| ≤ totalSize as := by
  induction as with
  | nil => simp at h
  | cons w ws ih =>
    rw [show totalSize (w::ws) = |w| + totalSize ws by rfl]
    rcases List.mem_cons.mp h with rfl | hw
    · exact le_add_of_nonneg_right (total_nonneg _)
    · exact (ih hw).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem total_bound (as ws : List ℝ) (h : ∀ w ∈ ws, w ∈ as) :
    totalSize ws ≤ ws.length * totalSize as := by
  induction ws with
  | nil => simp [totalSize]
  | cons w ws ih =>
    have hw := total_mem (h w (by simp))
    have hs := ih (fun v hv => h v (by simp [hv]))
    rw [show totalSize (w::ws) = |w| + totalSize ws by rfl, List.length_cons,
        Nat.cast_succ]
    linarith

theorem cost_monotone {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    dilCost x ≤ dilCost y := by
  have hw : width x ≤ width y := Nat.add_le_add_right
    (Nat.ceil_mono (by rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans h)]; exact h)) _
  apply card_le_card
  exact Icc_subset_Icc (by omega) (by omega)

def roundCost (L r : ℕ) (as : List ℝ) : ℕ :=
  4 * (2^(1*(L+1)^as.length))^r * dilCost (r*totalSize as)

theorem roundCost_pos (L r : ℕ) (as : List ℝ) : 0 < roundCost L r as := by
  have hp := dilCost_pos (r*totalSize as)
  unfold roundCost
  positivity

theorem whole_round {X : Finset ℝ} (hx : Small X 1) (as ws : List ℝ) (L : ℕ)
    {r : ℕ} (hr : ws.length ≤ r) (hw : ∀ w ∈ ws, w ∈ as) {T : ℝ} (hT : 0 < T) :
    count T (lin (digits T (box L X as)) ws) ≤
    roundCost L r as * count T (box (L+1) X as) := by
  have hco : dilCost (totalSize ws) ≤ dilCost (r*totalSize as) :=
    cost_monotone (total_nonneg _) ((total_bound as ws hw).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (total_nonneg _)))
  have hg := lin_count hx L T as ws hw
  have hh := hg.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by positivity) hr))
  refine (rounded_bound hT _ ws).trans ?_
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hh) hco).trans_eq (by unfold roundCost; ring)

def globalCost (L r : ℕ) (as : List ℝ) : ℝ :=
  Real.log (roundCost L r as : ℝ) + boxCost L 1 as

theorem rounded_log {X : Finset ℝ} (hx : Small X 1) (as ws : List ℝ)
    (ha : ∀ w ∈ as, w ≠ 0) {L : ℕ} (hL : 0 < L)
    {r : ℕ} (hr : ws.length ≤ r) (hw : ∀ w ∈ ws, w ∈ as) {T : ℝ} (hT : 0 < T) :
    (count T (lin (digits T (box L X as)) ws) : ℝ) ≤
    Real.exp (slope L ^ as.length * logCount T (box L X as) + globalCost L r as) := by
  have h₁ : (0:ℝ) < roundCost L r as := Nat.cast_pos.mpr (roundCost_pos _ _ _)
  have h₂ : (0:ℝ) < count T (box (L+1) X as) :=
    Nat.cast_pos.mpr (count_pos _ ⟨_,(hx.box_bound _ _).zero⟩)
  refine (Nat.cast_le.mpr (whole_round hx as ws L hr hw hT)).trans ?_
  rw [Nat.cast_mul, ← Real.log_le_iff_le_exp (mul_pos h₁ h₂),
      Real.log_mul h₁.ne' h₂.ne']
  have h := grow_box hL as ha hx T
  unfold globalCost
  unfold logCount at *
  linarith

open Filter Topology in
theorem side_choice (s ε : ℝ) (he : 0 < ε) (k : ℕ) :
    ∃ L : ℕ, 0 < L ∧ slope L ^ k * s < s+ε := by
  have hh : Tendsto (fun n : ℕ => 1 + (1:ℝ) / ((n:ℝ)+1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hp := (hh.pow k).mul_const s
  rw [one_pow,one_mul] at hp
  obtain ⟨n,hn⟩ := (hp.eventually (gt_mem_nhds (show s < s+ε by linarith))).exists
  refine ⟨n+1,Nat.succ_pos n,?_⟩
  have h : slope (n+1) = 1 + 1 / ((n:ℝ)+1) := by
    unfold slope
    rw [Nat.cast_succ, add_div, div_self (by positivity : (n:ℝ)+1 ≠ 0)]
  rw [h]
  exact hn

end LinearSums
