module
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


variable {L : Type*} [Nonempty L]

theorem sum_sup (S : Finset V) (w : V → ℝ) (hw : ∀ i, 0 < w i)
    (g : V → L → ℝ) (M : ℝ)
    (h : ∀ t : V → L, ∑ i ∈ S, w i * g i (t i) ≤ M) :
    ∑ i ∈ S, w i * sSup (Set.range (g i)) ≤ M := by
  classical
  induction S using Finset.induction_on generalizing M with
  | empty =>
    obtain ⟨l⟩ := ‹Nonempty L›
    simpa using h (fun _ => l)
  | insert i S hi ih =>
    rw [sum_insert hi, add_comm, ← le_sub_iff_add_le]
    apply ih
    intro t
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, ← le_div_iff₀' (hw i)]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨l,rfl⟩
    rw [le_div_iff₀' (hw i), le_sub_iff_add_le]
    have hu := h (Function.update t i l)
    rw [sum_insert hi, Function.update_self] at hu
    have he : ∑ j ∈ S, w j * g j (Function.update t i l j) =
        ∑ j ∈ S, w j * g j (t j) := by
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rwa [he] at hu

/-- The local scales may vary independently. A common scale would not be
sufficient here. Neither the local nor global supremum is assumed attained. -/
theorem separate (w : V → ℝ) (hw : ∀ i, 0 < w i)
    (g : V → L → ℝ) (hg : ∀ i l, 0 ≤ g i l)
    (bad : Finset V) (M : ℝ)
    (h : ∀ S : Finset V, bad ⊆ S → ∀ t : V → L,
      ∑ i ∈ S, w i * g i (t i) ≤ M) :
    (∀ i, BddAbove (Set.range (g i))) ∧
    Summable (fun i => w i * sSup (Set.range (g i))) ∧
    0 ≤ (∑' i, w i * sSup (Set.range (g i))) ∧
    (∑' i, w i * sSup (Set.range (g i))) ≤ M := by
  classical
  have ha (S : Finset V) (t : V → L) : ∑ i ∈ S, w i * g i (t i) ≤ M := by
    refine le_trans ?_ (h (bad ∪ S) subset_union_left t)
    exact sum_le_sum_of_subset_of_nonneg subset_union_right
      (fun i _ _ => mul_nonneg (hw i).le (hg i _))
  have hb (i : V) : BddAbove (Set.range (g i)) := by
    refine ⟨M / w i, ?_⟩
    rintro _ ⟨l,rfl⟩
    rw [le_div_iff₀' (hw i)]
    simpa using ha {i} (fun _ => l)
  have hn (i : V) : 0 ≤ w i * sSup (Set.range (g i)) := by
    obtain ⟨l⟩ := ‹Nonempty L›
    exact mul_nonneg (hw i).le ((hg i l).trans (le_csSup (hb i) (Set.mem_range_self l)))
  have hs (S : Finset V) : ∑ i ∈ S, w i * sSup (Set.range (g i)) ≤ M :=
    sum_sup S w hw g M (ha S)
  exact ⟨hb, summable_of_sum_le hn hs, tsum_nonneg hn, Real.tsum_le_of_sum_le hn hs⟩

end TriplePrice.Mean
