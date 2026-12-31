module

public import CommutingLifts.LieVerticesLocalSplitPrimeField

/-!
# The canonical scalar structure on the actual prime-field model
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

open Smith

variable (p : ℕ) [Fact p.Prime]

theorem away_unit (x : (primeIdeal p).primeCompl) :
    IsUnit (Int.castRingHom (ZMod p) x.val) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply Ideal.mem_primeCompl_iff.mp x.property
  exact Ideal.mem_span_singleton.mpr ((CharP.intCast_eq_zero_iff (ZMod p) p _).mp h)

def residueRing : Zp p →+* ZMod p :=
  IsLocalization.lift (M := (primeIdeal p).primeCompl) (g := Int.castRingHom (ZMod p))
    (away_unit p)

@[simp] theorem residueRing_apply (x : ℤ) :
    residueRing p (algebraMap ℤ (Zp p) x) = (x : ZMod p) :=
  IsLocalization.lift_eq (M := (primeIdeal p).primeCompl) (g := Int.castRingHom (ZMod p))
    (away_unit p) x

/-- These structures are used explicitly and never registered globally. -/
@[implicit_reducible] def residueAlgebra : Algebra (Zp p) (ZMod p) :=
  (residueRing p).toAlgebra

variable (V : Type) [AddCommGroup V] [Module (ZMod p) V]

@[implicit_reducible] def residueModule : Module (Zp p) V :=
  Module.compHom V (residueRing p)

attribute [local instance] residueAlgebra residueModule

theorem residueTower : IsScalarTower (Zp p) (ZMod p) V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

end
end CommutingLifts.LieVertices.LocalSplit
