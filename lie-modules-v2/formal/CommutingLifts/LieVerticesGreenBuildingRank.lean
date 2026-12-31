module
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import CommutingLifts.LieVerticesWeylBasis

/-!
# Extract the Steinberg dimension from the regular kernel basis.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin MulAction Equiv
namespace Flags.Partition.Normal
open scoped Symmetry TensorProduct
open _root_.CommutingLifts.LieVertices.Small
open _root_.CommutingLifts.LieVertices.Regular

variable {n p : ℕ} {P : Subgroup (Sn n)} [Fact p.Prime]
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)
    (K : Type) [Field K] [CharP K p]

local notation "X" => Letter n
local notation "J" => Index P (Letter n)
local notation "Z" => OrbitCoh K P (Letter n)
local notation "W" => Building K P
local notation "Y" => Representation.asModule (localRep K grp)

variable (S : Sylow p (MulAut P)) [Fintype (Weyl P)]

include grp s K S in
theorem upper_rank (hn : 1 ≤ n) : finrank K W = Nat.card S := by
  let a : X := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨B⟩ := Grid.exists_grid s
  obtain ⟨w,hw⟩ := regular_basis grp s K S B hn a
  let : Finite (Sections P X) := Nat.finite_of_card_ne_zero
    (by rw [section_card s hn];exact pow_ne_zero _ (ne_of_gt Nat.card_pos))
  let := Fintype.ofFinite (Sections P X)
  let b := (coordinates grp s K a).trans (LinearEquiv.ofBijective _ hw).symm
  have e := b.finrank_eq
  change finrank K (Sections P X → Z ⊗[K] W) = finrank K (unipotent s S → Z) at e
  rw [finrank_pi_fintype,finrank_pi_fintype,sum_const,sum_const,card_univ,card_univ,
    smul_eq_mul,smul_eq_mul,Module.finrank_tensorProduct,
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    unipotent,inside_order s _ hn,← section_card s hn,lower_dimension K hn,
    mul_assoc,mul_comm (Nat.card S.toSubgroup)] at e
  have hz : 0 < Nat.card (Sections P X) := by
    rw [section_card s hn]
    exact pow_pos Nat.card_pos _
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _)
    (Nat.eq_of_mul_eq_mul_left hz e)

end Flags.Partition.Normal

end LieVertices

end
end CommutingLifts
