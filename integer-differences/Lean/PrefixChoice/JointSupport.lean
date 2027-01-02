module
public import PrefixChoice.Sphere
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic

/-!
# Two families of columns linked by diagonal relations

The union of the supports of the relations suffices over a finite field.
A single relation nonzero at every index need not exist.
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset Matrix Module
open scoped Classical

variable {K R S : Type} [Field K] [Fintype R] [Fintype S]

noncomputable def width (v : R → S → K) : ℕ :=
  finrank K (Submodule.span K (Set.range v))

theorem width_le (v : R → S → K) : width v ≤ Fintype.card R := by
  simpa [width,← Matrix.finrank_span_range_row] using! rank_le_card_height (of v)

theorem width_nullity (v : R → S → K) :
    width v + finrank K (LinearMap.ker (of v).mulVecLin) = Fintype.card S := by
  simpa [width,Matrix.finrank_range_mulVecLin,← Matrix.finrank_span_range_row,finrank_pi] using!
    (of v).mulVecLin.finrank_range_add_finrank_ker

theorem joint_support (u v : R → S → K)
    (h : ∀ i, ∃ c : R → K, c i ≠ 0 ∧
      ∀ z : S → K, ∑ r, (c r * (v r ⬝ᵥ z)) • u r = 0) :
    width u + width v ≤ Fintype.card R := by
  obtain ⟨B,e,he,hspan,hli⟩ := exists_linearIndependent' K u
  let _ := Fintype.ofInjective e he
  let A := {r // r ∉ Set.range e}
  let v' : A → S → K := fun r => v r
  have hker : LinearMap.ker (of v').mulVecLin ≤ LinearMap.ker (of v).mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    have hzero (r : R) (hr : r ∉ Set.range e) : v r ⬝ᵥ z = 0 :=
      congrFun hz (⟨r,hr⟩ : A)
    funext i
    change v i ⬝ᵥ z = 0
    by_cases hi : i ∈ Set.range e
    · obtain ⟨b,rfl⟩ := hi
      obtain ⟨c,hc,hs⟩ := h (e b)
      have hb : ∑ j, (c (e j) * (v (e j) ⬝ᵥ z)) • (u ∘ e) j = 0 := by
        refine Eq.trans (Fintype.sum_of_injective e he _ _ ?_ (fun j => rfl)) (hs z)
        intro r hr
        simp [hzero r hr]
      exact (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp hli _ hb) b)).resolve_left hc
    exact hzero i hi
  have hw : width u ≤ Fintype.card B := by
    unfold width
    rw [← hspan]
    exact width_le _
  have hc : Fintype.card A = Fintype.card R - Fintype.card B := by
    rw [show Fintype.card A = _ from Fintype.card_subtype_compl (fun r => r ∈ Set.range e)]
    exact congrArg (fun k => Fintype.card R - k)
      (Fintype.card_congr (Equiv.ofInjective e he).symm)
  have hk := Submodule.finrank_mono hker
  have h₁ := width_nullity v
  have h₂ := width_nullity v'
  have h₃ : width v' ≤ Fintype.card A := width_le v'
  have h₄ := Fintype.card_le_of_injective e he
  omega

end PrefixChoice.Stencil
