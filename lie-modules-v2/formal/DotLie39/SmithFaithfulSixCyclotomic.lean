import DotLie39.SmithFaithfulSixPrimary
import DotLie39.SmithFaithfulSixRepresentationTest

/-!
# Actual cyclotomic faithful sixth-root action: rank and integer primary torsion

No Smith factor counts or concrete monomial representation are supplied
as hypotheses. The operator is the original right Dynkin element acting
in the now constructed actual normalized-coset representation.
-/
namespace DotLie39.SmithFaithfulSix
open CommutingLifts LieVertices Dynkin Smith CycleCount OrbitTorsion
open Module NumberField
open scoped Classical

noncomputable section

variable (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {6} ℚ F]
local notation "R" => 𝓞 F

def faithfulRoot : Rˣ :=
  ((CycloQuot.integralZeta_spec 6 F).isUnit (by decide)).unit

theorem faithfulRoot_val : (faithfulRoot F : R) = CycloQuot.integralZeta 6 F :=
  IsUnit.unit_spec _

theorem faithfulRoot_pow : faithfulRoot F ^ 6 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, faithfulRoot_val, (CycloQuot.integralZeta_spec 6 F).pow_eq_one]
  rfl

theorem faithfulRoot_primitive :
    IsPrimitiveRoot (algebraMap R F (faithfulRoot F : R)) 6 := by
  rw [faithfulRoot_val]
  exact (CycloQuot.integralZeta_spec 6 F).map_of_injective
    RingOfIntegers.coe_injective

/-- Actual right operator on the 120 normalized coset coordinate lines. -/
def faithfulOperator : Module.End R (Normalized → R) :=
  RightAction.acting (faithfulRepresentation (faithfulRoot F) (faithfulRoot_pow F))
    (element R 6)

theorem faithful_cyclotomic_rank :
    finrank F ((faithfulOperator F).baseChange F).range = 22 := by
  unfold faithfulOperator
  rw [RightAction.rank RingOfIntegers.coe_injective
      (faithfulLines (faithfulRoot F) (faithfulRoot_pow F)) (by decide)
      (faithfulRoot_primitive F) F]
  unfold count
  rw [← Nat.card_eq_fintype_card]
  exact faithfulLines_good_card (faithfulRoot F) (faithfulRoot_pow F) (faithfulRoot_primitive F)

/-- Over the actual ring of integers, the torsion of the original
right operator's cokernel, viewed as an integer module. -/
theorem faithful_cyclotomic_torsion :
    Nonempty (Submodule.torsion R ((Normalized → R) ⧸ (faithfulOperator F).range)
      ≃ₗ[ℤ] (Fin 6 → ZMod 2) × (Fin 2 → ZMod 3)) := by
  let u := faithfulLines (faithfulRoot F) (faithfulRoot_pow F)
  let ξ := algebraMap R F (faithfulRoot F : R)
  let z (p : ℕ) := CycloQuot.integralZeta 6 F ^ (6/p)
  have hζ (p : ℕ) (hp : p ∈ (6 : ℕ).primeFactors) : IsPrimitiveRoot (z p) p :=
    CycloQuot.divisor_root 6 F (Nat.mem_primeFactors.mp hp).2.1
  obtain ⟨e⟩ := right_integer_columns (m := 6) u RingOfIntegers.coe_injective
    (by decide) (by decide) (faithfulLines_period (faithfulRoot F) (faithfulRoot_pow F))
    (faithfulRoot_primitive F) z hζ
  let W (q : PrimeSix) :=
    Lost (RightAction.lines u) ξ q.val → Fin (finrank ℤ R / (q.val-1)) → ZMod q.val
  have g := primarySixProduct W
  have h2 : Fintype.card (Lost (RightAction.lines u) ξ 2) = 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact faithfulLines_lost_two_card (faithfulRoot F) (faithfulRoot_pow F) (faithfulRoot_primitive F)
  have h3 : Fintype.card (Lost (RightAction.lines u) ξ 3) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact faithfulLines_lost_three_card (faithfulRoot F) (faithfulRoot_pow F) (faithfulRoot_primitive F)
  have h₂ : Fintype.card (Lost (RightAction.lines u) ξ 2) *
      Fintype.card (Fin (finrank ℤ R / (2-1))) = 6 := by
    rw [h2,Fintype.card_fin,CycloQuot.integer_rank 6 F]
    decide
  have h₃ : Fintype.card (Lost (RightAction.lines u) ξ 3) *
      Fintype.card (Fin (finrank ℤ R / (3-1))) = 2 := by
    rw [h3,Fintype.card_fin,CycloQuot.integer_rank 6 F]
    decide
  have e2 : W primeSixTwo ≃ₗ[ℤ] (Fin 6 → ZMod 2) :=
    rectangularFamily (ZMod 2) 6 h₂
  have e3 : W primeSixThree ≃ₗ[ℤ] (Fin 2 → ZMod 3) :=
    rectangularFamily (ZMod 3) 2 h₃
  exact ⟨(e.trans g).trans (e2.prodCongr e3)⟩

end
end DotLie39.SmithFaithfulSix
