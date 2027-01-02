module
public import WeightBlocks.Schedules
public import Mathlib.Data.Fintype.EquivFin

/-!
# Ordering the selected coordinates, replacements and padding
The order of the first block depends only on the selected subset.
-/

@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset Real
open scoped Classical

variable {I C F : Type*} [Fintype I] {N : ℕ}

def firstSlot {U : Finset C} (h : U.card ≤ N) (i : U) : Fin N :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe U) i).castLE h

abbrev Rest (d : I → ℕ) (n : ℕ) :=
  (Σ j, Fin (d j)) ⊕ Fin (n - ∑ j, d j)

abbrev Pieces (U : Finset C) (d : I → ℕ) (N : ℕ) := U ⊕ Rest d (N-U.card)

def layout {U : Finset C} {d : I → ℕ} (h : U.card + ∑ j, d j ≤ N) :
    Pieces U d N ≃ Fin N :=
  let hrest : Fintype.card (Rest d (N-U.card)) = N-U.card := by
    simp only [Rest,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma]
    omega
  ((Equiv.sumCongr (Fintype.equivFinOfCardEq (Fintype.card_coe U))
      (Fintype.equivFinOfCardEq hrest)).trans finSumFinEquiv).trans
    (finCongr (show U.card + (N-U.card) = N by omega))

theorem layout_start {U : Finset C} {d : I → ℕ} (h : U.card + ∑ j, d j ≤ N)
    (hu : U.card ≤ N) (i : U) : layout h (.inl i) = firstSlot hu i := by
  apply Fin.ext
  rfl

def read (v : Fin N → F → ℝ) (U : Finset C) (i : C) (z : F) : ℝ :=
  if hu : U.card ≤ N then
    if hi : i ∈ U then v (firstSlot hu ⟨i,hi⟩) z else 0
  else 0

theorem read_slot {U : Finset C} (v : Fin N → F → ℝ) (hu : U.card ≤ N)
    (i : U) (z : F) :
    read v U i z = v (firstSlot hu i) z := by
  simp [read, hu, i.property]

variable [Fintype F]

structure Law (p : F → ℝ) : Prop where
  pos : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

structure Test (p a v : F → ℝ) : Prop where
  pos : ∀ z, 0 ≤ v z
  small : ∀ z, v z ≤ 1
  ok : ∑ z, p z * (exp (a z) * v z) ≤ 1

variable {p a v : F → ℝ} {h g : ℝ}

theorem Price.law (d : Price p a h g) : Law p := ⟨d.p_nonneg,d.p_sum⟩

def reserve (p a : F → ℝ) (g : ℝ) (z : F) : ℝ :=
  p z * exp (a z - g)

theorem reserve_law (d : Price p a h g) : Law (reserve p a g) := by
  refine ⟨fun z => mul_nonneg (d.p_nonneg z) (exp_pos _).le,?_⟩
  simp only [reserve,offset_sum d,sub_self,exp_zero]

theorem reserve_bound (g : ℝ) (hv : Test p a v) :
    ∑ z, reserve p a g z * v z ≤ exp (-g) := by
  have hh := mul_le_mul_of_nonneg_left hv.ok (exp_pos (-g)).le
  rw [mul_one,mul_sum] at hh
  apply le_trans _ hh
  refine sum_le_sum fun z _ => le_of_eq ?_
  rw [reserve,sub_eq_add_neg,exp_add]
  ring

theorem Test.integral {r : F → ℝ} (hv : Test p a v) (hr : Law r) :
    0 ≤ ∑ z, r z * v z ∧ ∑ z, r z * v z ≤ 1 := by
  refine ⟨sum_nonneg fun z _ => mul_nonneg (hr.pos z) (hv.pos z),?_⟩
  exact (sum_le_sum (s:=univ) fun z _ =>
    mul_le_of_le_one_right (hr.pos z) (hv.small z)).trans hr.total.le

end
end WeightBlocks.Pool
