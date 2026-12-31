module

public import CommutingLifts.LieVerticesSmallNormalCoordinates

/-!
# Counting the normalizer and the Weyl group
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Equiv Actual

namespace FreeAction

variable {n p : ℕ} {P : Subgroup (Sn n)} (h : Supported P (Letter n) p)

local notation "T" => Index P (Letter n)

include h

theorem normalizer_order :
    Nat.card (NormGroup P) =
      Nat.card (MulAut P) * (Nat.card P ^ Nat.card T * (Nat.card T).factorial) := by
  let e := Equiv.ofBijective (assemble h) ⟨assemble_injective h,assemble_surjective h⟩
  rw [← Nat.card_congr e,Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_perm]

theorem weyl_order (hn : 1 ≤ n) :
    Nat.card (Weyl P) =
      Nat.card (MulAut P) * (Nat.card P ^ (Nat.card T - 1) * (Nat.card T).factorial) := by
  have ht : 1 ≤ Nat.card T := by
    let x : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
    exact @Nat.card_pos T ⟨Flags.Partition.label P x⟩ _
  have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (P.subgroupOf (NormGroup P))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.le_normalizer (H := P))).toEquiv] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P))
  rw [show Nat.card (Weyl P) * Nat.card P = Nat.card (NormGroup P) from he.symm,
    normalizer_order h,mul_assoc (Nat.card (MulAut P)) (_ * _) _,mul_right_comm _ _ (Nat.card P),
    ← pow_succ,Nat.sub_add_cancel ht]

end FreeAction

end
end CommutingLifts.LieVertices.Small
