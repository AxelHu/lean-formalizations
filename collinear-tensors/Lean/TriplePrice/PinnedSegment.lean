module
public import TriplePrice.Pinning
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

/-!
# A pinned objective along a common splitting segment

The comparison uses the concavity of the actual prefix minima. Neither
the individual entries nor the minimizing minors have to interpolate.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile
open Finset
open TriplePrice.Pin

variable {J : Type*} [Fintype J] [LinearOrder J] {t : ℝ}

def Segment (x y z : J → ℝ) (t : ℝ) :=
  ∀ j, (1 - t) * initialSum x j + t * initialSum y j ≤ initialSum z j

def stop (z : J → ℝ) (c : ℝ) := ∑ j, max (c - z j) 0

/-- We need only the prefix ending just below this threshold. -/
theorem Segment.stop_le {x y z : J → ℝ} (h : Segment x y z t) (hz : Monotone z)
    (ht : 0 ≤ t) (hu : t ≤ 1) (c : ℝ) :
    stop z c ≤ (1 - t) * stop x c + t * stop y c := by
  let s := univ.filter fun i => z i < c
  have hx (v : J → ℝ) : (∑ i ∈ s, (c - v i)) ≤ stop v c := by
    refine le_trans (sum_le_sum (fun i _ => le_max_left (c - v i) 0)) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _
  have he : stop z c = ∑ i ∈ s, (c - z i) := by
    unfold stop s
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  have hm : (1-t) * ∑ i ∈ s, x i + t * ∑ i ∈ s, y i ≤ ∑ i ∈ s, z i := by
    by_cases hn : s.Nonempty
    · let k := s.max' hn
      have hk : k ∈ s := max'_mem _ _
      have hs : s = univ.filter fun i => i ≤ k := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun hi => le_max' _ i hi
        · intro hi
          exact mem_filter.mpr ⟨mem_univ _, (hz hi).trans_lt (mem_filter.mp hk).2⟩
      rw [hs, sum_filter, sum_filter, sum_filter]
      exact h k
    · simp [not_nonempty_iff_eq_empty.mp hn]
  rw [he]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (hx x) (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left (hx y) ht))
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib]
  linarith

variable [OrderTop J]

theorem Segment.objective_le {x y z : J → ℝ} (h : Segment x y z t) (hz : Monotone z)
    (ht : 0 ≤ t) (hu : t ≤ 1) (b u : J → ℝ) (hb : ∀ i, 1 ≤ b i) :
    objective b u z ≤ (1-t) * objective b u x + t * objective b u y := by
  have he (v : J → ℝ) : objective b u v = ∑ i, cost b i * stop v (u i) := by
    unfold objective penalty stop
    simp only [mul_sum]
    rw [sum_comm]
  rw [he, he, he, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hpos : 0 ≤ cost b i := by unfold cost; split <;> linarith [hb i]
  have hl := mul_le_mul_of_nonneg_left (h.stop_le hz ht hu (u i)) hpos
  linarith

variable {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)] [∀ i, OrderTop (A i)]

def defect (h x y : (i : I) → A i → ℝ) :=
  (∑ i, objective (h i) (x i) (y i)) - ∑ i, objective (h i) (x i) (x i)

def supported (h x z : (i : I) → A i → ℝ) :=
  ∑ i, ∑ j, h i j * initialSum (z i) j ≤ ∑ i, ∑ j, h i j * initialSum (x i) j

omit [∀ i, OrderTop (A i)] in
theorem supported_refl (h x : (i : I) → A i → ℝ) : supported h x x := le_rfl

/-- Use the doubled support plus one final threshold exactly as in the
pinning lemma. A factor t will cancel against the exact anchor motion. -/
theorem segment_loss (h x y z : (i : I) → A i → ℝ)
    (hh : ∀ i j, 1 ≤ h i j) (hx : ∀ i, Monotone (x i)) (hz : ∀ i, Monotone (z i))
    (ht : 0 ≤ t) (hu : t ≤ 1) (hs : supported h x z)
    (hc : ∀ i, Segment (x i) (y i) (z i) t) :
    (∑ i, ∑ j, |x i j - z i j|) ≤ t * defect h x y := by
  have ha := pinning h x z hh hx hs
  have hb := sum_le_sum (s := univ) (fun i _ =>
    (hc i).objective_le (hz i) ht hu (h i) (x i) (hh i))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hb
  unfold defect
  linarith only [ha, hb]

end TriplePrice.Profile
