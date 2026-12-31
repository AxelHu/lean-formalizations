import DotLie39.SmithFaithfulSixRawMoves
import DotLie39.SmithFaithfulSixIntegerBasis
import DotLie39.SmithFaithfulSixIntegerRank
import DotLie39.SmithFaithfulSixIntegralBasis
import DotLie39.SmithFaithfulSixOperatorProduct
import DotLie39.SmithFaithfulSixInvariantTorsion

/-!
The actual integer Dynkin endomorphism and the original script's
row matrices are one and the same in the true integral cyclotomic
basis; all entries are defined by explicit raw word rotations.
-/
namespace DotLie39.SmithFaithfulSix
open CommutingLifts LieVertices Dynkin MulOpposite NumberField Module
open DotLie39.SmithSixInteger
open scoped Classical Matrix
noncomputable section

abbrev Coords := Normalized × Fin 2

def rawRowMove (k : Fin 5) : Matrix Coords Coords ℤ :=
  fun (x,j) (y,i) =>
    if wordOf y.val = prefixStep k (wordOf x.val) then
      ((!![0,-1;1,1] : Matrix (Fin 2) (Fin 2) ℤ) ^
        prefixPhase k (wordOf x.val)) i j
    else 0

def rawRowProduct : ℕ → Matrix Coords Coords ℤ
  | 0 => 1
  | k+1 => if hk : k<5 then rawRowProduct k * (1 - rawRowMove ⟨k,hk⟩) else 0

theorem original_coordinates_card : Fintype.card Coords = 240 := by
  rw [Fintype.card_prod, normalized_card, Fintype.card_fin]

variable (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {6} ℚ F]

/-- Each individual raw word move equals the transpose of the
genuine restricted-scalar matrix, with row=(source,coefficient). -/
theorem rawRowMove_eq_actual (B : Basis (Fin 2) ℤ (𝓞 F))
    (h0 : B 0 = 1) (h1 : B 1 = CycloQuot.integralZeta 6 F) (k : Fin 5) :
    rightRowStep (faithfulRepresentation (faithfulRoot F) (faithfulRoot_pow F))
      (B.smulTower' (faithfulBasis (𝓞 F))) k.val = rawRowMove k := by
  ext a b
  rcases a with ⟨x,j⟩
  rcases b with ⟨y,i⟩
  change ((faithfulMove (faithfulRoot F) (cycle 6 (k.val+2))).restrictScalars ℤ).toMatrix
      (B.smulTower' (faithfulBasis (𝓞 F))) (B.smulTower' (faithfulBasis (𝓞 F)))
      (y,i) (x,j) = _
  rw [faithfulMove_integer_block F B h0 h1, wordOf_prefix_phase]
  unfold rawRowMove
  have H : y = (cycle 6 (k.val+2))⁻¹ • x ↔
      wordOf y.val = prefixStep k (wordOf x.val) := by
    rw [← actual_prefix_step k x]
    exact ⟨fun h=>congrArg (fun z:Normalized=>wordOf z.val) h,
      fun h=>Subtype.ext (wordOf_injective h)⟩
  rw [H]
  by_cases he : wordOf y.val = prefixStep k (wordOf x.val) <;> simp [he]

theorem rawRowProduct_eq_actual (B : Basis (Fin 2) ℤ (𝓞 F))
    (h0 : B 0 = 1) (h1 : B 1 = CycloQuot.integralZeta 6 F)
    (n : ℕ) (hn : n≤5) :
    rightRowProduct (faithfulRepresentation (faithfulRoot F) (faithfulRoot_pow F))
      (B.smulTower' (faithfulBasis (𝓞 F))) n = rawRowProduct n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rightRowProduct,rawRowProduct,dite_eq_left (by omega : n<5),ih (by omega)]
    exact congrArg (fun A => rawRowProduct n * (1-A))
      (rawRowMove_eq_actual F B h0 h1 ⟨n,by omega⟩)

/-- No basis assumption: the actual basis exists, and the original
five-factor integer row matrix is exactly the operator in that basis. -/
theorem original_integer_matrix :
    ∃ B : Basis (Fin 2) ℤ (𝓞 F),
      B 0 = 1 ∧ B 1 = CycloQuot.integralZeta 6 F ∧
      (LinearMap.toMatrix (B.smulTower' (faithfulBasis (𝓞 F)))
        (B.smulTower' (faithfulBasis (𝓞 F))) ((faithfulOperator F).restrictScalars ℤ))ᵀ =
        rawRowProduct 5 := by
  obtain ⟨B,h0,h1⟩ := faithful_six_integer_basis F
  exact ⟨B,h0,h1,(faithfulOperator_rowMatrix F _).trans
    (rawRowProduct_eq_actual F B h0 h1 5 (by decide))⟩

theorem faithful_integer_rank :
    Module.finrank ℤ ((faithfulOperator F).restrictScalars ℤ).range = 44 := by
  rw [integer_range_rank,faithful_cyclotomic_rank]

theorem faithful_integer_torsion :
    Nonempty (Submodule.torsion ℤ
      ((Normalized→𝓞 F) ⧸ ((faithfulOperator F).restrictScalars ℤ).range) ≃ₗ[ℤ]
      ((Fin 4→ZMod 2) × (Fin 2→ZMod 6))) := by
  obtain ⟨e⟩ := faithful_cyclotomic_invariant_torsion F
  exact ⟨(integerTorsionEquiv (faithfulOperator F)).trans e⟩

/-- Actual row-wise matrix-vector multiplication agrees with the
restriction in the same integral basis, not an unproved rank transfer. -/
theorem original_integer_row_apply (B : Basis (Fin 2) ℤ (𝓞 F))
    (h0 : B 0 = 1) (h1 : B 1 = CycloQuot.integralZeta 6 F)
    (v : Normalized→𝓞 F) :
    (B.smulTower' (faithfulBasis (𝓞 F))).equivFun
      ((faithfulOperator F).restrictScalars ℤ v) =
      ((B.smulTower' (faithfulBasis (𝓞 F))).equivFun v) ᵥ* rawRowProduct 5 := by
  let C := B.smulTower' (faithfulBasis (𝓞 F))
  have hm := (faithfulOperator_rowMatrix F C).trans
    (rawRowProduct_eq_actual F B h0 h1 5 (by decide))
  rw [← hm, Matrix.vecMul_transpose]
  exact (LinearMap.toMatrix_mulVec_repr C C ((faithfulOperator F).restrictScalars ℤ) v).symm

/-- An exact relabeling to the script's 120 normalized words and the
two coefficient indices. Enumeration order is immaterial. -/
def rawWordCoordinates : Coords ≃ ({w : List ℕ // w∈words} × Fin 2) :=
  normalizedWordEquiv.prodCongr (Equiv.refl (Fin 2))

end
end DotLie39.SmithFaithfulSix
