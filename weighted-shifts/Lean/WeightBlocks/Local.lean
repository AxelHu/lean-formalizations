module
public import WeightBlocks.Cheap
public import Mathlib.Data.Finset.Powerset

/-!
# Exhaustive half-set tests inside a single group
-/
@[expose] public section
namespace WeightBlocks.Rare
noncomputable section
open Finset

abbrev Marks (m : ℕ) := Finset (Fin (2*m))

def checks (m : ℕ) : List (Marks m) := (univ.powersetCard m).toList

variable {m : ℕ}

theorem listed {b : Marks m} : b ∈ checks m ↔ b.card = m := by
  simp only [checks, mem_toList, mem_powersetCard, subset_univ, true_and]

theorem there_is_a_check (m : ℕ) : checks m ≠ [] := by
  have hb : m ≤ (univ : Marks m).card := by simp; omega
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq hb
  have hh := listed.mpr hs
  intro he
  rw [he] at hh
  simp at hh

theorem disjoint_check (a : Fin (2*m) → ℕ) (ha : ∑ x, a x ≤ m) :
    ∃ b ∈ checks m, ∑ x ∈ b, a x = 0 := by
  let P : Finset (Fin (2*m)) := {x | 0 < a x}
  have hp : P.card ≤ m := by
    have hh : ∑ x ∈ P, 1 ≤ ∑ x ∈ P, a x :=
      sum_le_sum fun x hx => (mem_filter.mp hx).2
    simp only [sum_const, smul_eq_mul, mul_one] at hh
    exact hh.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ P)
      (fun _ _ _ => Nat.zero_le _)).trans ha)
  have hc : m ≤ Pᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨b,hb,hc'⟩ := exists_subset_card_eq hc
  refine ⟨b, listed.mpr hc', sum_eq_zero fun x hx => ?_⟩
  have hz : x ∉ P := mem_compl.mp (hb hx)
  exact Nat.eq_zero_of_not_pos fun hw => hz (mem_filter.mpr ⟨mem_univ _,hw⟩)

def step (T : ℕ) (a : Fin (2*m) → ℕ) (W : ℝ) (b : Marks m) : ℝ :=
  W/1000 + 2*T*(1-1/1000)*((∑ x ∈ b, a x : ℕ) : ℝ)

def cap (T : ℕ) (a : Fin (2*m) → ℕ) : ℝ :=
  2*T*((∑ x, a x : ℕ) : ℝ)

variable {W Z : ℝ} {T : ℕ} {a : Fin (2*m) → ℕ}

theorem step_le (b : Marks m) :
    step T a W b ≤ W/1000 + (1-1/1000)*cap T a := by
  have hh : (∑ x ∈ b, a x : ℕ) ≤ ∑ x, a x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ b) fun _ _ _ => Nat.zero_le _
  have hb : ((∑ x ∈ b, a x : ℕ):ℝ) ≤ ((∑ x, a x : ℕ):ℝ) := Nat.cast_le.mpr hh
  unfold step cap
  rw [show (1-1/1000:ℝ)*(2*T*((∑ x, a x : ℕ) : ℝ)) =
      2*T*(1-1/1000)*((∑ x, a x : ℕ) : ℝ) by ring]
  gcongr

theorem all_le (l : List (Marks m)) (hw : W ≤ Z) (hz : cap T a ≤ Z) :
    l.foldl (step T a) W ≤ Z := by
  induction l generalizing W with
  | nil => exact hw
  | cons b l ih =>
    rw [List.foldl_cons]
    exact ih (by linarith only [hw,hz,step_le (T:=T) (a:=a) (W:=W) b])

theorem all_nonneg (l : List (Marks m)) (hw : 0 ≤ W) :
    0 ≤ l.foldl (step T a) W := by
  induction l generalizing W with
  | nil => exact hw
  | cons b l ih =>
    rw [List.foldl_cons]
    apply ih
    unfold step
    positivity

theorem group_bound (T : ℕ) (a : Fin (2*m) → ℕ) (hw : 0 ≤ W) :
    (checks m).foldl (step T a) W ≤ W/1000 + cap T a := by
  have hc : 0 ≤ cap T a := by unfold cap; positivity
  cases he : checks m with
  | nil => exact (there_is_a_check m he).elim
  | cons b l =>
    rw [List.foldl_cons]
    exact all_le l (by linarith only [hc, step_le (T:=T) (a:=a) (W:=W) b])
      (by linarith only [hw])

end
end WeightBlocks.Rare
