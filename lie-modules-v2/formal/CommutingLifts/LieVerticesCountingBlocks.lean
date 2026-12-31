module
public import CommutingLifts.LieVerticesCountingActions

/-!
# Regular blocks and their permutation action
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

/-- Wreath coordinates indexed by the starting block. -/
@[ext] structure Blocks (C G : Type) where
  shift : C
  base : C → G

namespace Blocks

variable {C G X : Type}

def coordinates (C G : Type) : Blocks C G ≃ C × (C → G) where
  toFun w := (w.shift,w.base)
  invFun z := ⟨z.1,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype C] [Fintype G] : Fintype (Blocks C G) :=
  Fintype.ofEquiv _ (coordinates C G).symm

theorem order (C G : Type) [Finite C] [Finite G] :
    Nat.card (Blocks C G) = Nat.card C * Nat.card G ^ Nat.card C := by
  rw [Nat.card_congr (coordinates C G),Nat.card_prod,Nat.card_fun]

variable [Group C] [Group G]

instance : Group (Blocks C G) where
  one := ⟨1,fun _ => 1⟩
  mul v w := ⟨v.shift * w.shift,fun i => v.base (w.shift * i) * w.base i⟩
  inv v := ⟨v.shift⁻¹,fun i => (v.base (v.shift⁻¹ * i))⁻¹⟩
  mul_assoc v w u := by
    apply Blocks.ext
    · exact mul_assoc _ _ _
    · funext i
      change v.base (w.shift * (u.shift * i)) * w.base (u.shift * i) * u.base i =
        v.base (w.shift * u.shift * i) * (w.base (u.shift * i) * u.base i)
      rw [mul_assoc,mul_assoc]
  one_mul v := by
    apply Blocks.ext
    · exact one_mul _
    · funext i
      exact one_mul _
  mul_one v := by
    apply Blocks.ext
    · exact mul_one _
    · funext i
      change v.base (1 * i) * 1 = v.base i
      rw [one_mul, mul_one]
  inv_mul_cancel v := by
    apply Blocks.ext
    · exact inv_mul_cancel _
    · funext i
      change (v.base (v.shift⁻¹ * (v.shift * i)))⁻¹ * v.base i = 1
      rw [inv_mul_cancel_left,inv_mul_cancel]

def shiftHom (C G : Type) [Group C] [Group G] : Blocks C G →* C where
  toFun w := w.shift
  map_mul' _ _ := rfl
  map_one' := rfl

variable [MulAction G X]

instance : MulAction (Blocks C G) (C × X) where
  smul w z := (w.shift * z.1, w.base z.1 • z.2)
  one_smul _ := Prod.ext (one_mul _) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) (mul_smul _ _ _)

theorem act (w : Blocks C G) (i : C) (x : X) :
    w • (i,x) = (w.shift*i, w.base i • x) := rfl

instance [Nonempty X] [FaithfulSMul G X] : FaithfulSMul (Blocks C G) (C × X) where
  eq_of_smul_eq_smul h := by
    apply Blocks.ext
    · obtain ⟨x⟩ := ‹Nonempty X›
      exact mul_right_cancel (congrArg Prod.fst (h (1,x)))
    · funext i
      exact eq_of_smul_eq_smul (α := X) (fun x => congrArg Prod.snd (h (i,x)))

end Blocks

end
end CommutingLifts.LieVertices.Counting
