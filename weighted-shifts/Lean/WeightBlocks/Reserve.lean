module
public import WeightBlocks.Chernoff

/-!
# One good event for the entire bill
-/

@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset Real
open scoped Classical

variable {C F I : Type*} [Fintype C] [DecidableEq C] [Fintype F] [Fintype I]

def slot (a : F → ℝ) (h ε y : ℝ) (x : C → F) : ℝ :=
  if x ∈ lower C a h ε then y else 0

theorem slot_cost {p a : F → ℝ} {h g ε y : ℝ} (d : Price p a h g)
    (he : 0 ≤ ε) (hy : 0 ≤ y) :
    ∑ x : C → F, mass p x * slot a h ε y x ≤ y * bound (Fintype.card C) h g ε := by
  simp only [slot, mul_ite, mul_zero, sum_ite_mem, univ_inter, ← sum_mul]
  rw [mul_comm y]
  exact mul_le_mul_of_nonneg_right (low_probability C d he) hy

theorem slot_nonneg {a : F → ℝ} {h ε y : ℝ} (hy : 0 ≤ y) (x : C → F) :
    0 ≤ slot a h ε y x := by
  unfold slot
  split
  · exact hy
  · exact le_rfl

def demand (L : ℕ) (α ε h : ℝ) := α * ((1-ε) * L * h)

theorem reaches {p a : F → ℝ} {h g ε α y : ℝ} (d : Price p a h g)
    (hal : 0 ≤ α) (hy : demand (Fintype.card C) α ε h ≤ y*g)
    (x : C → F) :
    demand (Fintype.card C) α ε h ≤ (∑ i, α * a (x i)) + slot a h ε y x * g := by
  unfold slot
  rw [← mul_sum]
  split
  · exact le_add_of_nonneg_of_le (mul_nonneg hal
      (sum_nonneg fun i _ => d.a_nonneg (x i))) hy
  · rename_i he
    simp only [lower, mem_filter, mem_univ, true_and, not_lt] at he
    rw [zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left he hal

theorem markov_half {X : Type*} [Fintype X] {f w : X → ℝ} {D : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hf : ∀ x, 0 ≤ f x) (hd : 0 < D)
    (hs : (∑ x, w x * f x) ≤ D/2) :
    ∃ G : Finset X, 1/2 ≤ (∑ x ∈ G, w x) ∧ ∀ x ∈ G, f x ≤ D := by
  classical
  let G : Finset X := {x | f x ≤ D}
  have h₁ : (∑ x ∈ univ \ G, w x) * D ≤ D/2 := by
    rw [sum_mul]
    apply le_trans _ hs
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ G))
      fun x _ _ => mul_nonneg (hw x) (hf x))
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hw x)
    exact le_of_lt (lt_of_not_ge fun hh => (mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨mem_univ x,hh⟩))
  have h₂ : ∑ x ∈ univ \ G, w x ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [h₁]
  refine ⟨G,?_,fun x hx => (mem_filter.mp hx).2⟩
  linarith only [h₂, sum_sdiff (f:=w) (subset_univ G),hw₁]

theorem good_event (C : Type*) [Fintype C] [DecidableEq C] [Nonempty I]
    {p : F → ℝ} {a : I → F → ℝ} {h g y : I → ℝ} {ε D : ℝ}
    (d : ∀ j, Price p (a j) (h j) (g j))
    (he : 0 ≤ ε) (hy : ∀ i, 0 ≤ y i) (hd : 0 < D)
    (hb : (∑ i, y i * bound (Fintype.card C) (h i) (g i) ε) ≤ D/2) :
    ∃ G : Finset (C → F), 1/2 ≤ (∑ x ∈ G, mass p x) ∧
      ∀ x ∈ G, ∑ i, slot (a i) (h i) ε (y i) x ≤ D := by
  obtain ⟨j⟩ := ‹Nonempty I›
  apply markov_half (mass_nonneg (d j).p_nonneg) (mass_sum C (d j).p_sum)
    (fun x => sum_nonneg fun i _ => slot_nonneg (hy i) x) hd
  simp only [mul_sum]
  rw [sum_comm]
  exact le_trans (sum_le_sum fun i _ => slot_cost (d i) he (hy i)) hb

end
end WeightBlocks.Pool
