module
public import WeightBlocks.Blocks

/-!
# Conditional product laws of full output length
-/
@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset Real
open scoped Classical

variable {I C F : Type*} [Fintype I] [Fintype F]
variable {p : F → ℝ} {a : I → F → ℝ} {g h : I → ℝ}
variable {N n : ℕ} {d : I → ℕ} {U : Finset C}

def draw (p : F → ℝ) (a : I → F → ℝ) (g : I → ℝ)
    (b : Rest d n) : F → ℝ :=
  match b with
  | .inl ⟨i,_⟩ => reserve p (a i) (g i)
  | .inr _ => p

theorem draw_law [Nonempty I] (P : ∀ i, Price p (a i) (h i) (g i))
    (b : Rest d n) : Law (draw p a g b) := by
  obtain ⟨j⟩ := ‹Nonempty I›
  rcases b with ⟨i,_⟩|_
  · exact reserve_law (P i)
  · exact (P j).law

theorem draw_product (P : ∀ i, Price p (a i) (h i) (g i)) (j : I)
    (v : Rest d n → F → ℝ) (hv : ∀ b, Test p (a j) (v b)) :
    (∏ b, ∑ z, draw p a g b z * v b z) ≤ exp (-(d j:ℝ)*g j) := by
  have : Nonempty I := ⟨j⟩
  let f := fun b => ∑ z, draw p a g b z * v b z
  have hz (b : Rest d n) : 0 ≤ f b ∧ f b ≤ 1 := (hv b).integral (draw_law P b)
  let c (b : Rest d n) : ℝ := match b with
    | .inl ⟨i,_⟩ => if i = j then exp (-g i) else 1
    | .inr _ => 1
  have hle (b : Rest d n) : f b ≤ c b := by
    rcases b with ⟨i,t⟩|t
    · change _ ≤ if i = j then exp (-g i) else 1
      split
      · subst i
        exact reserve_bound (g j) (hv (.inl ⟨j,t⟩))
      · exact (hz _).2
    · exact (hz _).2
  apply le_trans (prod_le_prod₀ (s:=univ) (fun b _ => (hz b).1) (fun b _ => hle b))
  rw [Fintype.prod_sum_type,Fintype.prod_sigma]
  simp only [c,prod_const_one,mul_one,prod_const,card_univ,Fintype.card_fin]
  have he (i : I) :
      (if i = j then exp (-g i) else 1) ^ d i =
        if i = j then exp (-(d i:ℝ)*g i) else 1 := by
    split
    · rw [← exp_natCast_mul,mul_neg,neg_mul]
    · exact one_pow _
  simp only [he, prod_ite_eq', mem_univ, ite_eq_left, le_refl]

def atom (z : F) : F → ℝ := fun y => if z = y then 1 else 0

theorem atom_law (z : F) : Law (atom z) := by
  refine ⟨fun y => ?_, ?_⟩
  · unfold atom
    split <;> norm_num
  · simp [atom]

def row (p : F → ℝ) (a : I → F → ℝ) (g : I → ℝ) (x : C → F)
    (b : Pieces U d N) : F → ℝ :=
  Sum.elim (fun i : U => atom (x i)) (draw p a g) b

theorem row_law [Nonempty I] (P : ∀ i, Price p (a i) (h i) (g i))
    (x : C → F) (b : Pieces U d N) : Law (row p a g x b) := by
  cases b with
  | inl i => exact atom_law _
  | inr b => exact draw_law P _

theorem row_product (P : ∀ i, Price p (a i) (h i) (g i)) (j : I)
    (H : U.card + ∑ i, d i ≤ N) (x : C → F) (v : Fin N → F → ℝ)
    (hv : ∀ i, Test p (a j) (v i)) :
    (∏ b, ∑ z, row p a g x b z * v (layout H b) z) ≤
      exp (-(d j:ℝ)*g j) * ∏ i ∈ U, read v U i (x i) := by
  have hu : U.card ≤ N := by omega
  rw [Fintype.prod_sum_type]
  have h₁ : (∏ b : U, ∑ z, row p a g x (.inl b : Pieces U d N) z *
      v (layout H (.inl b)) z) = ∏ i ∈ U, read v U i (x i) := by
    rw [← prod_finset_coe (fun i => read v U i (x i)) U]
    refine prod_congr rfl fun i _ => ?_
    rw [layout_start H hu,read_slot v hu]
    simp [row,atom]
  rw [h₁, mul_comm]
  apply mul_le_mul_of_nonneg_right
  · exact draw_product P j (fun b => v (layout H (.inr b))) (fun _ => hv _)
  · refine prod_nonneg fun i hi => ?_
    rw [read_slot v hu (⟨i,hi⟩:U)]
    exact (hv _).pos _

end
end WeightBlocks.Pool
