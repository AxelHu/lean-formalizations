import DotLie39.SmithFaithfulSixCyclotomic

/-!
# The genuine right Dynkin product, and the original row-matrix order

The original acting map is anti-multiplicative. Right action on
basis vectors followed by transposition reproduces the row convention
and the left-to-right five move factors in the original integer script.
-/
namespace DotLie39
open CommutingLifts LieVertices Dynkin Smith MonoidAlgebra MulOpposite
open Module NumberField
open scoped Classical Matrix

noncomputable section

section
variable {R G V : Type} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  (τ : Representation R Gᵐᵒᵖ V)

theorem right_acting_one : RightAction.acting τ (1 : A R G) = 1 := by
  rw [← map_one (MonoidAlgebra.of R G),RightAction.acting_of,op_one,map_one]

theorem right_acting_mul (a b : A R G) :
    RightAction.acting τ (a*b) = RightAction.acting τ b * RightAction.acting τ a := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h =>
      rw [← map_mul,RightAction.acting_of,op_mul,map_mul,
        RightAction.acting_of,RightAction.acting_of]
    | add b c hb hc => rw [mul_add,map_add,hb,hc,map_add,add_mul]
    | smul r b hb => rw [mul_smul_comm,map_smul,hb,map_smul,smul_mul_assoc]
  | add a c ha hc => rw [add_mul,map_add,ha,hc,map_add,mul_add]
  | smul r a ha => rw [smul_mul_assoc,map_smul,ha,map_smul,mul_smul_comm]
end

section
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ}
    (τ : Representation R (Sn n)ᵐᵒᵖ V)

/-- The successive right moves: the next factor acts on the left of
the earlier maps, hence is applied *after* the earlier maps. -/
def rightInitial : ℕ → Module.End R V
  | 0 => 1
  | k+1 => (1 - τ (op (cycle n (k+2)))) * rightInitial k

theorem acting_initialProduct (k : ℕ) :
    RightAction.acting τ (initialProduct R n k) = rightInitial τ k := by
  induction k with
  | zero => exact right_acting_one τ
  | succ k ih =>
    rw [initialProduct,right_acting_mul,map_sub,right_acting_one,RightAction.acting_of,
      rightInitial,ih]

variable {I : Type} [Fintype I] [DecidableEq I] (B : Basis I ℤ V)

/-- Row matrices in integral coordinates, before multiplying the
successive factors. -/
def rightRowStep (k : ℕ) : Matrix I I ℤ :=
  (LinearMap.toMatrix B B ((τ (op (cycle n (k+2)))).restrictScalars ℤ))ᵀ

def rightRowProduct : ℕ → Matrix I I ℤ
  | 0 => 1
  | k+1 => rightRowProduct k * (1 - rightRowStep τ B k)

theorem acting_initialProduct_rowMatrix (k : ℕ) :
    (LinearMap.toMatrix B B ((RightAction.acting τ (initialProduct R n k)).restrictScalars ℤ))ᵀ =
      rightRowProduct τ B k := by
  rw [acting_initialProduct]
  induction k with
  | zero =>
    change (LinearMap.toMatrix B B (1 : Module.End ℤ V))ᵀ = 1
    rw [LinearMap.toMatrix_one,Matrix.transpose_one]
  | succ k ih =>
    rw [rightInitial,rightRowProduct,← ih]
    change (LinearMap.toMatrix B B
      ((1 - (τ (op (cycle n (k+2)))).restrictScalars ℤ) *
        (rightInitial τ k).restrictScalars ℤ))ᵀ = _
    rw [LinearMap.toMatrix_mul, map_sub,LinearMap.toMatrix_one,
      Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_one]
    rfl
end

namespace SmithFaithfulSix

variable (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {6} ℚ F]

theorem faithfulOperator_moves :
    faithfulOperator F = rightInitial (faithfulRepresentation (faithfulRoot F) (faithfulRoot_pow F)) 5 :=
  acting_initialProduct _ 5

variable {I : Type} [Fintype I] [DecidableEq I] (B : Basis I ℤ (Normalized → 𝓞 F))

/-- Exactly the ordered five factors at j=2,3,4,5,6 of the actual
integer row-matrix (in any integral basis). -/
theorem faithfulOperator_rowMatrix :
    (LinearMap.toMatrix B B ((faithfulOperator F).restrictScalars ℤ))ᵀ =
      rightRowProduct (faithfulRepresentation (faithfulRoot F) (faithfulRoot_pow F)) B 5 :=
  acting_initialProduct_rowMatrix _ _ 5

end SmithFaithfulSix
end
end DotLie39
