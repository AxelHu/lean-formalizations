import CodedPair
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

/-! A covering bound for the sampled image mass. Pieces are allowed to
overlap. Only the list of numbers of pieces and the total parent budget
are used in the counting argument. -/
structure FiniteCover (X : Type) where
  parents : Finset ℕ
  parts : ℕ → Finset ℕ
  piece : ℕ → ℕ → Set X
  budget : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ budget i
  total : ∑ i ∈ parents, budget i ≤ 1

namespace FiniteCover
variable {X : Type} [MeasurableSpace X] {η : Measure X} [IsProbabilityMeasure η]
    (C : FiniteCover X)

def Covers (x : X) (B : Set X) (price : ℝ) : Prop :=
  ∃ i ∈ C.parents, ∃ j ∈ C.parts i, x ∈ C.piece i j ∧ C.piece i j ⊆ B ∧
    (C.parts i).card * price ≤ C.budget i

def cheap (η : Measure X) (a : ℝ) (i j : ℕ) : Set X :=
  {x | x ∈ C.piece i j ∧ (C.parts i).card * η.real (C.piece i j) < a * C.budget i}

def exceptional (η : Measure X) (a : ℝ) : Set X :=
  ⋃ i ∈ C.parents, ⋃ j ∈ C.parts i, C.cheap η a i j

theorem cheap_total {a : ℝ} (ha : 0 ≤ a) (i : ℕ) :
    η.real (⋃ j ∈ C.parts i, C.cheap η a i j) ≤ a * C.budget i := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  by_cases h : C.parts i = ∅
  · rw [h, Finset.sum_empty]
    exact mul_nonneg ha (C.nonneg i)
  have hc : (0 : ℝ) < (C.parts i).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ => a * C.budget i) (fun j _ => ?_)).trans_eq (by simp)
  by_cases hj : (C.cheap η a i j).Nonempty
  · obtain ⟨x,hx⟩ := hj
    exact (mul_le_mul_of_nonneg_left
      (measureReal_mono (show C.cheap η a i j ⊆ C.piece i j from fun _ h' => h'.1)) hc.le).trans
        hx.2.le
  rw [not_nonempty_iff_eq_empty.mp hj, measureReal_empty, mul_zero]
  exact mul_nonneg ha (C.nonneg i)

theorem exceptional_le {a : ℝ} (ha : 0 ≤ a) : η.real (C.exceptional η a) ≤ a := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun i => a * C.budget i)
    (fun i _ => C.cheap_total ha i)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left C.total ha).trans_eq (mul_one a)

theorem mass_ge {x : X} {B : Set X} {a price : ℝ} (ha : 0 ≤ a)
    (hc : C.Covers x B price) (hx : x ∉ C.exceptional η a) :
    a * price ≤ η.real B := by
  obtain ⟨i,hi,j,hj,hx',hB,hp⟩ := hc
  have hk : a * C.budget i ≤ (C.parts i).card * η.real (C.piece i j) := by
    by_contra! h
    exact hx (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,mem_iUnion.mpr
      ⟨j,mem_iUnion.mpr ⟨hj,hx',h⟩⟩⟩⟩)
  have hn : (0 : ℝ) < (C.parts i).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j,hj⟩)
  refine le_trans ?_ (measureReal_mono hB)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hp ha).trans hk
end FiniteCover
end FlagRecovery.Smooth
