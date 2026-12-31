module

public import CommutingLifts.LieVerticesHigherRadical

/-!
# The primary decomposition by complementary multipliers
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Primary

variable {A : Type} [AddCommGroup A] (n : ℕ)

theorem solve (p : Index n) (x : KilledSub (p.val : ℤ) A) :
    ∃ y : A, ∀ q : Index n, other n q • y = if p = q then x.val else 0 := by
  obtain ⟨a,b,hab⟩ := (coprime n p).isCoprime
  have hx : (p.val : ℤ) • x.val = 0 := x.property
  refine ⟨b • x.val,?_⟩
  intro q
  by_cases h : p = q
  · subst q
    rw [ite_eq_left rfl,← Nat.cast_smul_eq_nsmul ℤ,smul_comm,← mul_smul]
    have he := congrArg (fun t : ℤ => t • x.val) hab
    rw [add_smul,mul_smul,hx,smul_zero,zero_add,one_smul] at he
    exact he
  have hd : p.val ∣ other n q :=
    dvd_prod_of_mem (fun r => r) (mem_erase.mpr
      ⟨fun e => h (Subtype.ext e),p.property⟩)
  obtain ⟨k,hk⟩ := hd
  rw [ite_eq_right h,smul_comm,hk,mul_comm,mul_smul,
    ← Nat.cast_smul_eq_nsmul ℤ p.val,hx,smul_zero,smul_zero]

variable (h : ∀ x : A, (∏ r ∈ n.primeFactors, r) • x = 0)

theorem surjective : Function.Surjective (projections n h) := by
  intro x
  choose y hy using fun p => solve n p (x p)
  refine ⟨∑ p, y p,?_⟩
  funext q
  apply Subtype.ext
  change other n q • ∑ p, y p = (x q).val
  rw [smul_sum]
  simp only [hy]
  simp

def split (hn : n ≠ 0) : A ≃ₗ[ℤ] ((p : Index n) → KilledSub (p.val : ℤ) A) :=
  LinearEquiv.ofBijective (projections n h) ⟨injective n h hn,surjective n h⟩

end Primary

end
end CommutingLifts.LieVertices.Higher
