module
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import CantorModuli.Forest
public import Mathlib.Tactic.Linarith

/-!
# Avoiding transfers near present and future boundaries

One finite sample space describes the finest parameter cells. At
step i, failures cost at most a fraction 1/8 in each cell left two
tests earlier. The last two tests can then be charged on the fly.
-/

@[expose] public section
namespace CantorModuli.Rotation
open Finset
open scoped Classical

variable {Ω : Type*}

noncomputable def left (pool : Finset Ω) (bad : ℕ → Finset Ω) : ℕ → Finset Ω
  | 0 => pool
  | i+1 => left pool bad i \ bad i

variable {pool : Finset Ω} {bad : ℕ → Finset Ω} {n : ℕ}

theorem nested (pool : Finset Ω) (bad : ℕ → Finset Ω) :
    Antitone (left pool bad) := by
  apply antitone_nat_of_succ_le
  intro i
  exact sdiff_subset

theorem lag_bound
    (h : ∀ i < n, 8 * #(left pool bad (i-2) ∩ bad i) ≤ #(left pool bad (i-2))) :
    ∀ i < n, #(left pool bad i) ≤ 2 * #(left pool bad (i+1)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have before (j : ℕ) (hj : j ≤ i) :
        #(left pool bad (j-1)) ≤ 2 * #(left pool bad j) := by
      cases j with
      | zero => simp; omega
      | succ j => exact ih j hj (by omega)
    have h₁ := before i le_rfl
    have h₂ := before (i-1) (by omega)
    rw [Nat.sub_sub,show 1+1=(2:ℕ) by rfl] at h₂
    have h₃ := h i hi
    have h₄ : #(left pool bad i ∩ bad i) ≤ #(left pool bad (i-2) ∩ bad i) :=
      card_le_card (inter_subset_inter (nested pool bad (Nat.sub_le _ _)) (Subset.refl _))
    have h₅ := card_sdiff_add_card_inter (left pool bad i) (bad i)
    rw [left]
    omega

theorem exists_safe (hp : pool.Nonempty)
    (h : ∀ i < n, 8 * #(left pool bad (i-2) ∩ bad i) ≤ #(left pool bad (i-2))) :
    ∃ ω ∈ pool, ∀ i < n, ω ∉ bad i := by
  have hz : ∀ i ≤ n, (left pool bad i).Nonempty := by
    intro i hi
    induction i with
    | zero => exact hp
    | succ i ih =>
      have hh := card_pos.mpr (ih (by omega))
      have hl := lag_bound h i hi
      exact card_pos.mp (by omega)
  obtain ⟨ω,hω⟩ := hz n le_rfl
  refine ⟨ω,nested pool bad (Nat.zero_le _) hω,?_⟩
  intro i hi
  exact (mem_sdiff.mp (show ω ∈ left pool bad (i+1) from nested pool bad hi hω)).2


/-- Local estimates need be checked only inside cells of an older
partition. Each older cell that meets the survivor set is intact. -/
theorem cell_avoidance {I : Type*} [Fintype I] (hp : pool.Nonempty)
    (cell : ℕ → Ω → I)
    (whole : ∀ i < n, ∀ x ∈ left pool bad (i-2), ∀ y ∈ pool,
      cell i y = cell i x → y ∈ left pool bad (i-2))
    (thin : ∀ i < n, ∀ u, 8 * #((pool ∩ bad i).filter (fun y => cell i y = u))
         ≤ #(pool.filter (fun y => cell i y = u))) :
    ∃ ω ∈ pool, ∀ i < n, ω ∉ bad i := by
  apply exists_safe hp
  intro i hi
  let s := left pool bad (i-2)
  have hs : s ⊆ pool := nested pool bad (Nat.zero_le _)
  have partition (t : Finset Ω) :
      #t = ∑ u, #(t.filter (fun y => cell i y = u)) := by
    symm
    simpa using sum_fiberwise_of_maps_to
      (show ∀ a ∈ t, cell i a ∈ (univ : Finset I) from fun _ _ => mem_univ _)
      (fun _ => (1:ℕ))
  rw [partition, partition s,mul_sum]
  apply sum_le_sum
  intro u _
  by_cases he : ∃ x ∈ s, cell i x = u
  · obtain ⟨x,hx,rfl⟩ := he
    have eq : s.filter (fun y => cell i y = cell i x) =
        pool.filter (fun y => cell i y = cell i x) := by
      ext y
      simp only [mem_filter]
      exact ⟨fun h => ⟨hs h.1,h.2⟩,fun h => ⟨whole i hi x hx y h.1 h.2,h.2⟩⟩
    rw [eq]
    exact (Nat.mul_le_mul_left 8 (card_le_card
      (filter_subset_filter _ (inter_subset_inter hs (Subset.refl _))))).trans (thin i hi _)
  have hz : (s ∩ bad i).filter (fun y => cell i y = u) = ∅ := by
    ext y
    simp only [mem_filter,mem_inter,notMem_empty,iff_false]
    exact fun h => he ⟨y,h.1.1,h.2⟩
  rw [hz,card_empty,Nat.mul_zero]
  exact Nat.zero_le _

end CantorModuli.Rotation
