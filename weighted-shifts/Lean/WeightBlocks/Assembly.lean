module
public import WeightBlocks.Kernels

/-!
# The actual distribution on output words
-/
@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset Real
open scoped Classical

variable {I C F : Type*} [Fintype I] [Fintype F]
variable {p : F → ℝ} {a : I → F → ℝ} {g h : I → ℝ}
variable {N : ℕ} {d : I → ℕ} {U : Finset C}

def column (p : F → ℝ) (a : I → F → ℝ) (g : I → ℝ) (x : C → F)
    (H : U.card + ∑ j, d j ≤ N) (i : Fin N) : F → ℝ :=
  row p a g x ((layout H).symm i)

def kernel (p : F → ℝ) (a : I → F → ℝ) (g : I → ℝ) (x : C → F)
    (H : U.card + ∑ j, d j ≤ N) (z : Fin N → F) : ℝ :=
  ∏ i, column p a g x H i (z i)

theorem kernel_law [Nonempty I] (P : ∀ i, Price p (a i) (h i) (g i))
    (x : C → F) (H : U.card + ∑ j, d j ≤ N) : Law (kernel p a g x H) := by
  have hr (i : Fin N) : Law (column p a g x H i) := row_law P _ _
  refine ⟨fun z => prod_nonneg (fun i _ => (hr i).pos _), ?_⟩
  rw [show ∑ z, kernel p a g x H z = ∏ i, ∑ z, column p a g x H i z from
    (Fintype.prod_sum _).symm]
  exact prod_eq_one fun i _ => (hr i).total

theorem kernel_bound (P : ∀ i, Price p (a i) (h i) (g i))
    (j : I) (H : U.card + ∑ i, d i ≤ N) (x : C → F)
    (v : Fin N → F → ℝ) (hv : ∀ i, Test p (a j) (v i)) :
    (∑ z, kernel p a g x H z * ∏ i, v i (z i)) ≤
      exp (-(d j:ℝ)*g j) * ∏ i ∈ U, read v U i (x i) := by
  let f (i : Fin N) (z : F) := column p a g x H i z * v i z
  have he : (∑ z, kernel p a g x H z * ∏ i, v i (z i)) = ∏ i, ∑ z, f i z := by
    rw [Fintype.prod_sum]
    simp only [f,kernel,prod_mul_distrib]
  rw [he, ← (layout H).prod_comp (fun i => ∑ z, f i z)]
  simp only [f,column,Equiv.symm_apply_apply]
  exact row_product P j H x v hv

variable {X Z : Type*} [Fintype Z]

def blend (G : Finset X) (p : X → ℝ) (K : X → Z → ℝ) (z : Z) : ℝ :=
  (∑ x ∈ G, p x * K x z) / ∑ x ∈ G, p x

theorem blend_law {G : Finset X} {q : X → ℝ} {K : X → Z → ℝ}
    (hp : ∀ x, 0 ≤ q x) (hg : 0 < ∑ x ∈ G, q x)
    (hk : ∀ x ∈ G, Law (K x)) : Law (blend G q K) := by
  refine ⟨fun z => div_nonneg (sum_nonneg fun x hx =>
    mul_nonneg (hp x) ((hk x hx).pos _)) hg.le,?_⟩
  simp only [blend,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  have he : (∑ x ∈ G, ∑ z, q x * K x z) = ∑ x ∈ G, q x := by
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_sum,(hk _ hx).total,mul_one]
  rw [he,mul_inv_cancel₀ hg.ne']

theorem blend_test {G : Finset X} {q : X → ℝ} {K : X → Z → ℝ} (v : Z → ℝ) :
    ∑ z, blend G q K z * v z =
    (∑ x ∈ G, q x * ∑ z, K x z * v z) / ∑ x ∈ G, q x := by
  simp only [blend, div_eq_mul_inv, mul_right_comm _ (∑ x ∈ G, q x)⁻¹, ← sum_mul]
  simp only [sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

end
end WeightBlocks.Pool
