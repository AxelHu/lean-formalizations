module
public import PrefixChoice.ListPrices

/-!
# Independent finite coordinates and an exchange identity
-/

@[expose] public section
noncomputable section
namespace PrefixChoice.Window.Sample
open Finset
open scoped Classical

variable {I V B Ω : Type} [Fintype I] [DecidableEq I] [Fintype V]

def chance [Fintype Ω] (p : Ω → ℝ) (E : Ω → Prop) := ∑ x, if E x then p x else 0

def law (p : I → V → ℝ) (x : I → V) := ∏ i, p i (x i)

theorem chance_nonneg [Fintype Ω] {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (E : Ω → Prop) :
    0 ≤ chance p E := by
  apply sum_nonneg
  intro x _
  split
  · apply hp
  · exact le_rfl

omit [DecidableEq I] [Fintype V] in
theorem law_nonneg {p : I → V → ℝ} (hp : ∀ i x, 0 ≤ p i x) (x : I → V) :
    0 ≤ law p x := prod_nonneg fun i _ => hp i _

theorem law_total {p : I → V → ℝ} (hp : ∀ i, ∑ x, p i x = 1) :
    ∑ x : I → V, law p x = 1 := by
  unfold law
  rw [← Fintype.prod_sum p]
  exact prod_eq_one fun i _ => hp i

def reads (E : (I → V) → Prop) (A : Finset I) :=
  ∀ x y : I → V, (∀ i ∈ A, x i = y i) → (E x ↔ E y)

def swapPart (A : Finset I) (x : (I → V) × (I → V)) : (I → V) × (I → V) :=
  (fun i => if i ∈ A then x.2 i else x.1 i,
   fun i => if i ∈ A then x.1 i else x.2 i)

omit [Fintype I] [Fintype V] in
theorem swapPart_twice (A : Finset I) (x : (I → V) × (I → V)) :
    swapPart A (swapPart A x) = x := by
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ A <;> simp [swapPart,hi]

def change (A : Finset I) : ((I → V) × (I → V)) ≃ ((I → V) × (I → V)) :=
  ⟨swapPart A,swapPart A,swapPart_twice A,swapPart_twice A⟩

omit [Fintype V] in
theorem exchange (p : I → V → ℝ) (A : Finset I) (x : (I → V) × (I → V)) :
    law p x.1 * law p x.2 = law p (change A x).1 * law p (change A x).2 := by
  unfold law
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ A <;> simp [change,swapPart,h,mul_comm]

theorem independent {p : I → V → ℝ} (hp : ∀ i, ∑ x, p i x = 1)
    {E F : (I → V) → Prop} {A C : Finset I}
    (he : reads E A) (hf : reads F C) (hd : Disjoint A C) :
    chance (law p) (fun x => E x ∧ F x) = chance (law p) E * chance (law p) F := by
  let P (x : (I → V) × (I → V)) := if E x.1 ∧ F x.1 then law p x.1 * law p x.2 else 0
  let Q (x : (I → V) × (I → V)) := if E x.1 ∧ F x.2 then law p x.1 * law p x.2 else 0
  have h : ∑ x, P x = ∑ x, Q x := by
    apply Fintype.sum_equiv (change C)
    intro x
    have ha : E x.1 ↔ E (change C x).1 := by
      apply he
      intro i hi
      have hu : i ∉ C := fun h => disjoint_left.mp hd hi h
      simp [change,swapPart,hu]
    have hb : F x.1 ↔ F (change C x).2 := by
      apply hf
      intro i hi
      simp [change,swapPart,hi]
    unfold P Q
    simp only [ha,hb,exchange p C x]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  calc
    _ = ∑ x, ∑ y, P (x,y) := by
      unfold chance P
      apply sum_congr rfl
      intro x _
      simp only [sum_ite_irrel,sum_const_zero,← mul_sum,law_total hp,mul_one]
      by_cases hh : E x ∧ F x <;> simp only [hh,ite_eq_right,not_false_eq_true]
    _ = ∑ x, ∑ y, Q (x,y) := h
    _ = _ := by
      unfold chance Q
      rw [sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      by_cases h₁ : E x <;> by_cases h₂ : F y <;> simp [h₁,h₂]

end PrefixChoice.Window.Sample
