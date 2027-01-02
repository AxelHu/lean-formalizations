module
public import WeightBlocks.Groups
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Removing one interior coordinate without increasing the price
-/

@[expose] public section
namespace WeightBlocks.Reduce
noncomputable section
open Finset

variable {C I : Type*} [Fintype C] [Fintype I]

def free (b : C → ℕ) (x : C → ℝ) : Finset C :=
  {i | 0 < x i ∧ x i < b i}

theorem find_direction (A : C → I → ℝ) (s : Finset C) (hs : Fintype.card I < s.card) :
    ∃ d : C → ℝ, (∀ i, d i ≠ 0 → i ∈ s) ∧ (∃ i, d i ≠ 0) ∧
      (∀ j, ∑ i, d i * A i j = 0) := by
  classical
  have hn : ¬LinearIndependent ℝ (fun i : s => A i) := by
    intro hl
    have hp := hl.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe] at hp
    exact hs.not_ge hp
  obtain ⟨f,hf,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let d : C → ℝ := Function.extend (fun i : s => (i:C)) f 0
  have hd (i : C) (hn : i ∉ s) : d i = 0 := by
    apply Function.extend_apply'
    rintro ⟨x,rfl⟩
    exact hn x.property
  have he (i : s) : d i = f i := Subtype.val_injective.extend_apply _ _ _
  refine ⟨d,fun j hj => Classical.byContradiction fun h => hj (hd j h), ⟨i, by rwa [he]⟩, ?_⟩
  intro j
  let ev : (I → ℝ) →+ ℝ :=
    { toFun := fun x => x j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hh := congrArg ev hf
  rw [map_sum, map_zero] at hh
  rw [← sum_subset (subset_univ s) (fun k _ hk => by rw [hd k hk,zero_mul]),
    ← sum_finset_coe]
  simp only [he]
  exact hh

theorem direction (A : C → I → ℝ) (s : Finset C) (hs : Fintype.card I < s.card) :
    ∃ d : C → ℝ, (∀ i, d i ≠ 0 → i ∈ s) ∧ (∃ i, d i ≠ 0) ∧
      (∀ j, ∑ i, d i * A i j = 0) ∧ ∑ i, d i ≤ 0 := by
  obtain ⟨d,hd,⟨i,hi⟩,he⟩ := find_direction A s hs
  rcases le_total (∑ i, d i) 0 with h|h
  · exact ⟨d,hd,⟨i,hi⟩,he,h⟩
  · refine ⟨fun i => -d i,fun i hh => hd i (neg_ne_zero.mp hh),
      ⟨i,neg_ne_zero.mpr hi⟩,fun j => ?_,?_⟩
    · simp only [neg_mul, sum_neg_distrib, he, neg_zero]
    · rw [sum_neg_distrib]
      exact neg_nonpos.mpr h

def time (b : ℕ) (x d : ℝ) : ℝ :=
  if 0 < d then (b-x)/d else x/(-d)

theorem time_spec {b : ℕ} {x d : ℝ} (hx : 0 < x) (hy : x < b) (hd : d ≠ 0) :
    0 < time b x d ∧ (x + time b x d*d = 0 ∨ x + time b x d*d = b) := by
  rcases lt_or_gt_of_ne hd with h|h
  · rw [time, ite_eq_right h.not_gt]
    refine ⟨div_pos hx (neg_pos.mpr h),Or.inl ?_⟩
    field_simp
    ring
  · rw [time, ite_eq_left h]
    refine ⟨div_pos (sub_pos.mpr hy) h,Or.inr ?_⟩
    rw [div_mul_cancel₀ _ hd]
    ring

theorem move_inside {b : ℕ} {x d τ : ℝ}
    (hx : 0 ≤ x) (hy : x ≤ b) (hτ : 0 ≤ τ) (hm : τ ≤ time b x d) :
    0 ≤ x + τ*d ∧ x + τ*d ≤ b := by
  rcases lt_or_ge 0 d with h|h
  · rw [time, ite_eq_left h, le_div_iff₀ h] at hm
    constructor
    · exact add_nonneg hx (mul_nonneg hτ h.le)
    · linarith
  · rcases h.eq_or_lt with he|hl
    · simpa [he] using And.intro hx hy
    · rw [time, ite_eq_right h.not_gt, le_div_iff₀ (neg_pos.mpr hl)] at hm
      constructor
      · linarith
      · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hτ h)).trans hy

end
end WeightBlocks.Reduce
