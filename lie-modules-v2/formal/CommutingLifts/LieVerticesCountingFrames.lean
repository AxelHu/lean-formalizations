module
public import CommutingLifts.LieVerticesCountingFamily
public import Mathlib.Algebra.Module.ZMod

/-!
# Counting linear frames and the order of the elementary automorphism group
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Module

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [AddCommGroup A] [Module (ZMod p) A]
    [Finite A]

/-- Extend an independent k-tuple by any vector off its span. -/
theorem frame_count (k : ℕ) :
    Nat.card {s : Fin k → A // LinearIndependent (ZMod p) s} =
      ∏ i ∈ range k, (p ^ finrank (ZMod p) A - p ^ i) := by
  let := Fintype.ofFinite A
  induction k with
  | zero =>
    have hs : Subsingleton {s : Fin 0 → A // LinearIndependent (ZMod p) s} :=
      inferInstance
    have hn : Nonempty {s : Fin 0 → A // LinearIndependent (ZMod p) s} :=
      ⟨⟨0,linearIndependent_empty_type⟩⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hs,hn⟩,range_zero,prod_empty]
  | succ k ih =>
    let F := {s : Fin k → A // LinearIndependent (ZMod p) s}
    have step (s : F) :
        Nat.card ((Submodule.span (ZMod p) (Set.range s.val))ᶜ : Set A) =
          p ^ finrank (ZMod p) A - p ^ k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set]
      change Fintype.card A -
        Fintype.card (Submodule.span (ZMod p) (Set.range s.val)) = _
      rw [Module.card_eq_pow_finrank (K := ZMod p),
        Module.card_eq_pow_finrank (K := ZMod p) (V := Submodule.span _ _),
        finrank_span_eq_card s.property, Fintype.card_fin, ZMod.card]
    rw [Nat.card_congr (equiv_linearIndependent (K := ZMod p) (V := A) k),
      Nat.card_sigma, sum_congr rfl (fun s _ => step s), sum_const, card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card, ih, prod_range_succ]

/-- Ordered bases, expressed as actual equivalences from a coordinate space. -/
def framesEquiv {b : ℕ} (h : finrank (ZMod p) A = b) :
    ((Fin b → ZMod p) ≃ₗ[ZMod p] A) ≃
      {s : Fin b → A // LinearIndependent (ZMod p) s} := by
  let B := Pi.basisFun (ZMod p) (Fin b)
  let f (e : (Fin b → ZMod p) ≃ₗ[ZMod p] A) :
      {s : Fin b → A // LinearIndependent (ZMod p) s} :=
    ⟨B.map e, (B.map e).linearIndependent⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro e e' he
    apply LinearEquiv.toLinearMap_injective
    apply B.ext
    intro i
    exact congrFun (congrArg Subtype.val he) i
  · rintro ⟨s,hs⟩
    let C := basisOfLinearIndependentOfCardEqFinrank' s hs
      ((Fintype.card_fin b).trans h.symm)
    refine ⟨B.equiv C (Equiv.refl _),Subtype.ext ?_⟩
    funext i
    change (B.equiv C _) (B i) = s i
    rw [Basis.equiv_apply]
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' s hs _) i

omit hp in
theorem frame_product (p b : ℕ) :
    (∏ i ∈ range b, (p^b - p^i)) = size p b * p^(b.choose 2) := by
  induction b with
  | zero => simp [size_zero]
  | succ b ih =>
    have h (i : ℕ) : p^(b+1) - p^(i+1) = p * (p^b - p^i) := by
      rw [pow_succ',pow_succ' p i,Nat.mul_sub]
    rw [prod_range_succ', prod_congr rfl (fun i _ => h i), prod_mul_distrib,
      prod_const, card_range, ih, pow_zero, size_succ, Nat.choose_succ_succ,
      Nat.choose_one_right, pow_add p b (b.choose 2)]
    ring

theorem frame_order {b : ℕ} (h : finrank (ZMod p) A = b) :
    Nat.card ((Fin b → ZMod p) ≃ₗ[ZMod p] A) = size p b * p^(b.choose 2) := by
  rw [Nat.card_congr (framesEquiv p h),frame_count,h,frame_product]

end
end CommutingLifts.LieVertices.Counting
