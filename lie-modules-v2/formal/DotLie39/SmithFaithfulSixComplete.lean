import DotLie39.SmithFaithfulSixOriginalMatrix
import DotLie39.SmithFaithfulSixIntegerFactors
import DotLie39.SmithFaithfulSixNormalizeActual
import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Complete faithful C6 integer Smith example
From the actual orbit representation, integral basis and integer
cokernel, construct genuine left and right linear equivalences of
the original 240-dimensional row matrix to the literal Smith diagonal.
-/
namespace DotLie39.SmithFaithfulSix
open CommutingLifts LieVertices NumberField Module
open DotLie39.SmithSixInteger
open scoped Classical Matrix
noncomputable section

variable (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {6} ℚ F]

/-- The actual restricted scalar operator is integrally equivalent to
38 ones, four twos, two sixes, and 196 zeros. The initially chosen
PID diagonal need not be ordered, positive or divisibility-normalized. -/
theorem faithful_integer_smith_normal_form :
    ∃ L R : (Normalized→𝓞 F) ≃ₗ[ℤ] (Fin 240→ℤ),
      ∀ v, L ((faithfulOperator F).restrictScalars ℤ v) =
        sixDiagonal (sixCanonicalFull (n:=196)) (R v) := by
  obtain ⟨B,_,_⟩ := faithful_six_integer_basis F
  let f := (faithfulOperator F).restrictScalars ℤ
  let C := B.smulTower' (faithfulBasis (𝓞 F))
  obtain ⟨r,t⟩ := f.range.smithNormalForm C
  obtain ⟨e⟩ := faithful_cyclotomic_torsion F
  obtain ⟨hr,hd,h2,h3⟩ := actual_integer_diagonal_profile
    (faithfulOperator F) (faithful_cyclotomic_rank F) e t
  subst r
  have ha (i : Fin 44) : 0 < (t.a i).natAbs ∧ (t.a i).natAbs ∣ 6 := by
    refine ⟨Int.natAbs_pos.mpr ?_,hd i⟩
    intro hz
    have H := t.snf i
    rw [hz,zero_smul] at H
    exact t.bN.ne_zero i (Subtype.ext H)
  obtain ⟨L,R,h⟩ := actual_smith_range_diagonal_240 t original_coordinates_card
  have h2' : sixCount (fun i => (t.a i).natAbs) (2∣·) = 6 := by
    rw [sixCount_eq_card]
    exact (@Fintype.card_congr _ _
      (@Subtype.fintype (Fin 44) (fun i => 2 ∣ (t.a i).natAbs)
        (fun _ => Classical.propDecidable _) (Fin.fintype 44))
      (@Subtype.fintype (Fin 44) (fun i => 2 ∣ (t.a i).natAbs)
        (fun i => Nat.decidable_dvd 2 (t.a i).natAbs) (Fin.fintype 44))
      (Equiv.refl _)).trans h2
  have h3' : sixCount (fun i => (t.a i).natAbs) (3∣·) = 2 := by
    rw [sixCount_eq_card]
    exact (@Fintype.card_congr _ _
      (@Subtype.fintype (Fin 44) (fun i => 3 ∣ (t.a i).natAbs)
        (fun _ => Classical.propDecidable _) (Fin.fintype 44))
      (@Subtype.fintype (Fin 44) (fun i => 3 ∣ (t.a i).natAbs)
        (fun i => Nat.decidable_dvd 3 (t.a i).natAbs) (Fin.fintype 44))
      (Equiv.refl _)).trans h3
  obtain ⟨L',R',h'⟩ := six_normalize_canonical_signed_fin240 t.a ha
    (by simp) h2' h3' 
  refine ⟨L.trans L',R.trans R',?_⟩
  intro v
  simp only [LinearEquiv.trans_apply]
  rw [h]
  exact h' (R v)

/-- The original word-rotation row matrix itself, not just a matrix
with the same predicted factors, has the canonical Smith diagonal. -/
theorem original_row_smith_over (F : Type) [Field F] [NumberField F]
    [IsCyclotomicExtension {6} ℚ F] :
    ∃ L R : (Coords→ℤ) ≃ₗ[ℤ] (Fin 240→ℤ),
      ∀ x, L (x ᵥ* rawRowProduct 5) =
        sixDiagonal (sixCanonicalFull (n:=196)) (R x) := by
  obtain ⟨B,h0,h1⟩ := faithful_six_integer_basis F
  let C := (B.smulTower' (faithfulBasis (𝓞 F))).equivFun
  obtain ⟨L,R,h⟩ := faithful_integer_smith_normal_form F
  refine ⟨C.symm.trans L,C.symm.trans R,?_⟩
  intro x
  have E := original_integer_row_apply F B h0 h1 (C.symm x)
  change C ((faithfulOperator F).restrictScalars ℤ (C.symm x)) =
    C (C.symm x) ᵥ* rawRowProduct 5 at E
  rw [LinearEquiv.apply_symm_apply] at E
  simp only [LinearEquiv.trans_apply,← E,LinearEquiv.symm_apply_apply]
  exact h (C.symm x)

/-- Absolute statement about the finite integer matrix: even the
cyclotomic field is constructed by the pinned Mathlib definition. -/
theorem original_row_smith_normal_form :
    ∃ L R : (Coords→ℤ) ≃ₗ[ℤ] (Fin 240→ℤ),
      ∀ x, L (x ᵥ* rawRowProduct 5) =
        sixDiagonal (sixCanonicalFull (n:=196)) (R x) := by
  let _ : IsCyclotomicExtension {6} ℚ (CyclotomicField 6 ℚ) :=
    CyclotomicField.isCyclotomicExtension 6 ℚ
  exact original_row_smith_over (CyclotomicField 6 ℚ)

/-- Literal finite diagonal as exported by the original numerical example;
the 196 zeros are included, rather than discarded from the invariant list. -/
theorem canonical_full_list :
    List.ofFn (sixCanonicalFull (n:=196)) =
      List.replicate 38 1 ++ List.replicate 4 2 ++ List.replicate 2 6 ++ List.replicate 196 0 := by
  decide

end
end DotLie39.SmithFaithfulSix
