import PixelTimes
import NeedleRows

noncomputable section
namespace FlagRecovery.Curve.Grid
open MeasureTheory Set Real Filter


/-! After deduplication a single input may serve many requests. Their
time intervals are disjoint. Sum over requests before counting sites. -/

def requests (n : ℕ) :=
  Finset.range (rows n) ×ˢ Finset.range (targets n)

def assigned (n : ℕ) (p : Pixel) (z : ℕ × ℕ) : Set ℝ :=
  if p = source n z.1 z.2 then slot n z.1 z.2 else ∅

theorem request_ok {n : ℕ} {z : ℕ × ℕ} (hz : z ∈ requests n) :
    z.1 < rows n ∧ z.2 < targets n := by
  simpa [requests] using hz

theorem assigned_hit {n : ℕ} {p : Pixel} {z : ℕ × ℕ} {s : ℝ}
    (h : 3 ≤ n) (hz : z ∈ requests n) (a : s ∈ assigned n p z) :
    p = source n z.1 z.2 ∧ s ∈ Icc (1/2:ℝ) 2 ∧ visit n p (goal n z.2) s := by
  obtain ⟨r,i⟩ := request_ok hz
  unfold assigned at a
  split at a
  next e =>
    subst p
    exact ⟨rfl,slot_time h r i a,slot_visit h r i a⟩
  next => exact False.elim a

theorem assigned_sum {n : ℕ} (h : 3 ≤ n) (p : Pixel) :
    (∑ z ∈ requests n, clock.real (assigned n p z)) ≤
      clock.real (accepts n (grid n) p) := by
  have dis : PairwiseDisjoint (↑(requests n)) (assigned n p) := by
    intro z hz y hy ne
    apply Set.disjoint_left.mpr
    intro s a b
    obtain ⟨e,_,v⟩ := assigned_hit h hz a
    obtain ⟨f,_,w⟩ := assigned_hit h hy b
    exact ne (Prod.ext (source_row (e.symm.trans f)) (goal_inj n (unique_output v w)))
  have m : ∀ z ∈ requests n, MeasurableSet (assigned n p z) := by
    intro z _
    unfold assigned
    split
    · exact slot_meas _ _ _
    · exact MeasurableSet.empty
  rw [← measureReal_biUnion_finset dis m]
  refine measureReal_mono ?_
  intro s a
  obtain ⟨z,b⟩ := mem_iUnion.mp a
  obtain ⟨hz,c⟩ := mem_iUnion.mp b
  obtain ⟨_,u,v⟩ := assigned_hit h hz c
  exact ⟨u,goal n z.2,Finset.mem_image.mpr
    ⟨z.2,Finset.mem_range.mpr (request_ok hz).2,rfl⟩,v⟩

theorem sum_requests {n : ℕ} (h : 3 ≤ n) :
    (rows n:ℝ) * targets n * tick n ≤ duration n (sites n) (grid n) := by
  have single (z : ℕ × ℕ) (hz : z ∈ requests n) :
      tick n ≤ ∑ p ∈ sites n, clock.real (assigned n p z) := by
    obtain ⟨r,i⟩ := request_ok hz
    have le := Finset.single_le_sum (f := fun p => clock.real (assigned n p z))
      (fun _ _ => measureReal_nonneg) (source_mem r i)
    simpa [assigned,slot_length h r i] using le
  calc
    _ = ∑ _ ∈ requests n, tick n := by
      rw [Finset.sum_const,nsmul_eq_mul,requests,Finset.card_product,
        Finset.card_range,Finset.card_range,Nat.cast_mul]
    _ ≤ ∑ z ∈ requests n, ∑ p ∈ sites n, clock.real (assigned n p z) :=
      Finset.sum_le_sum single
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun p _ => assigned_sum h p

theorem sharp_lower {n : ℕ} (h : 3 ≤ n) :
    ((sites n).card:ℝ) ≤ 18176 * 2^n * duration n (sites n) (grid n) := by
  calc
    _ ≤ 71 * (targets n:ℝ) := by exact_mod_cast site_count h
    _ = 18176 * 2^n * ((rows n:ℝ) * targets n * tick n) := by
      have e := (tick_spec h).2.2
      have f : (rows n:ℝ) * 2^n = targets n := by rw [targets,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      calc
        _ = 1136 * (targets n:ℝ) * (units n * tick n) := by rw [e]; ring
        _ = _ := by
          rw [units]
          conv_lhs => arg 2; arg 1; arg 2; rw [← f]
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_requests h) (by positivity)

theorem sites_nonempty {n : ℕ} (h : 3 ≤ n) : (sites n).Nonempty := by
  apply Finset.card_pos.mp
  apply lt_of_lt_of_le _ (Finset.card_le_card (grid_sites n))
  rw [grid_card]
  exact size_pos h

end FlagRecovery.Curve.Grid
