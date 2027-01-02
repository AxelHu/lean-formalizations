module
public import WeightBlocks.Local

/-!
# A simultaneous cheap test from arbitrary multiplicities
Each complete group is followed by the next one. No balancing condition
on the histogram of the visible letters is imposed.
-/

@[expose] public section
namespace WeightBlocks.Rare
noncomputable section
open Finset

variable {m : ℕ}

def entry (T : ℕ) (a : ℕ → Fin (2*m) → ℕ) (n : ℕ) : ℕ → ℝ :=
  Nat.rec (n:ℝ) fun t y => (checks m).foldl (step T (a t)) y

variable {T n : ℕ} {a : ℕ → Fin (2*m) → ℕ}

theorem entry_nonneg (a : ℕ → Fin (2*m) → ℕ) (T n t : ℕ) :
    0 ≤ entry T a n t := by
  induction t with
  | zero => exact Nat.cast_nonneg _
  | succ t ih => exact all_nonneg _ ih

theorem sum_cap (ha : ∑ t ∈ range T, ∑ x, a t x = n) :
    ∑ t ∈ range T, cap T (a t) = 2*T*(n:ℝ) := by
  unfold cap
  rw [← mul_sum, ← Nat.cast_sum, ha]

theorem entry_sum (ht : 0 < T) (ha : ∑ t ∈ range T, ∑ x, a t x = n) :
    ∑ t ∈ range T, entry T a n t ≤ 4*T*(n:ℝ) := by
  let W := entry T a n
  have hstep (t : ℕ) (_ : t ∈ range T) :
      W (t+1) ≤ W t * (1/1000) + cap T (a t) := by
    rw [mul_one_div]
    exact group_bound T (a t) (entry_nonneg a T n t)
  have hsum := sum_le_sum hstep
  rw [sum_add_distrib, ← sum_mul, sum_cap ha] at hsum
  have htel := sum_range_succ' W T
  rw [sum_range_succ] at htel
  have hstart : W 0 = n := rfl
  have hprev : 0 ≤ W T := entry_nonneg a T n T
  have hnt : (n:ℝ) ≤ T * (n:ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg n) (by exact_mod_cast ht)
  change ∑ t ∈ range T, W t ≤ 4*T*(n:ℝ)
  linarith only [hsum,htel,hstart,hprev,hnt,Nat.cast_nonneg (α:=ℝ) n]

theorem light_group (ht : 0 < T) (ha : ∑ t ∈ range T, ∑ x, a t x = n) :
    ∃ t < T, entry T a n t + cap T (a t) ≤ 6*n := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty (s:=range T) (nonempty_range_iff.mpr ht.ne')
    (fun t h' => h t (mem_range.mp h'))
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_cap ha] at hs
  linarith only [hs, entry_sum ht ha]

theorem cheap_group (ht : 0 < T) (ha : ∑ t ∈ range T, ∑ x, a t x = n)
    (hm : 3*n ≤ T*m) :
    ∃ t < T, ∃ l : List (Marks m), l <+: checks m ∧
      l.foldl (step T (a t)) (entry T a n t) ≤ 6*n/1000 := by
  obtain ⟨t, hi, hc⟩ := light_group ht ha
  have hx : 0 ≤ cap T (a t) := by unfold cap; positivity
  have hw := entry_nonneg a T n t
  have htot : ∑ x, a t x ≤ m := by
    have hb : T * ∑ x, a t x ≤ 3*n := by
      have hy : (T:ℝ)*((∑ x, a t x : ℕ):ℝ) ≤ 3*n := by
        unfold cap at hc
        linarith only [hc,hw]
      exact_mod_cast hy
    exact Nat.le_of_mul_le_mul_left (hb.trans hm) ht
  obtain ⟨b,hb,hz⟩ := disjoint_check _ htot
  obtain ⟨s,r,hr⟩ := List.mem_iff_append.mp hb
  refine ⟨t,hi,s ++ [b], ⟨r, by rw [hr]; simp⟩, ?_⟩
  have hle := all_le s (show entry T a n t ≤ 6*n by linarith only [hc,hx])
    (show cap T (a t) ≤ 6*n by linarith only [hc,hw])
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, step, hz,
    Nat.cast_zero, mul_zero, add_zero]
  linarith only [hle]

end
end WeightBlocks.Rare
