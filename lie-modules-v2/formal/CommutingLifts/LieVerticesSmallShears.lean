module

public import CommutingLifts.LieVerticesSmallStair
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness

/-!
# A p-power divisor of the automorphism group

The upper bound for the critical flags is also a divisor of the
order of the automorphism group. A triangular subgroup is enough,
so there is no need for an exact order formula for the general
linear group.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

namespace Bounds

variable {p : ℕ} {W : Type} [AddCommGroup W] [Module (ZMod p) W]

def shear (p : ℕ) {W : Type} [AddCommGroup W] [Module (ZMod p) W]
    (q : W × AddAut W) : AddAut (ZMod p × W) where
  toFun x := (x.1,x.1 • q.1 + q.2 x.2)
  invFun x := (x.1,q.2.symm (x.2 - x.1 • q.1))
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp only [Prod.mk_add_mk,add_smul,map_add]
    rw [add_add_add_comm]

theorem shear_injective : Function.Injective (shear p (W := W)) := by
  rintro ⟨a,f⟩ ⟨b,g⟩ he
  have hv (x : ZMod p × W) : x.1 • a + f x.2 = x.1 • b + g x.2 :=
    congrArg Prod.snd (DFunLike.congr_fun he x)
  exact Prod.ext (by simpa using hv (1,0)) (AddEquiv.ext fun x => by simpa using hv (0,x))

def triangular (p : ℕ) (W : Type) [AddCommGroup W] [Module (ZMod p) W] :
    AddSubgroup (AddAut (ZMod p × W)) where
  carrier := Set.range (shear p)
  zero_mem' := by
    refine ⟨(0,0),?_⟩
    apply AddEquiv.ext
    rintro ⟨x,y⟩
    change (x,x • (0 : W) + y) = (x,y)
    simp
  add_mem' := by
    rintro _ _ ⟨⟨a,f⟩,rfl⟩ ⟨⟨b,g⟩,rfl⟩
    refine ⟨(a + f b,f+g),?_⟩
    apply AddEquiv.ext
    rintro ⟨x,y⟩
    change (x,x • (a + f b) + f (g y)) = (x,x • a + f (x • b + g y))
    rw [smul_add,map_add,ZMod.map_smul,add_assoc]
  neg_mem' := by
    rintro _ ⟨⟨a,f⟩,rfl⟩
    refine ⟨(-f.symm a,-f),?_⟩
    apply AddEquiv.ext
    rintro ⟨x,y⟩
    change (x,x • (-f.symm a) + f.symm y) = (x,f.symm (y - x • a))
    rw [smul_neg,map_sub,ZMod.map_smul,sub_eq_add_neg,add_comm]

theorem shear_divides : Nat.card W * Nat.card (AddAut W) ∣ Nat.card (AddAut (ZMod p × W)) := by
  let f : (W × AddAut W) ≃ triangular p W :=
    Equiv.ofInjective (shear p) shear_injective
  rw [← Nat.card_prod,Nat.card_congr f]
  exact AddSubgroup.card_addSubgroup_dvd_card _

end Bounds

end
end CommutingLifts.LieVertices.Small
