module
public import CommutingLifts.LieVerticesRelativeModel
public import CommutingLifts.LieVerticesRelativeQuotientJoin
public import CommutingLifts.LieVerticesFlatModel

/-!
# A quotient of the affine vector space in homogeneous coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry Primal

namespace Affine

open scoped Flags.Flat.Shift

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V W : Type} [Group G]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W]


abbrev liftMap (f : V →ₗ[ZMod p] W) :=
  LinearMap.prodMap (LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) f

theorem lift_surjective {f : V →ₗ[ZMod p] W} (hf : Function.Surjective f) :
    Function.Surjective (liftMap p f) := by
  rintro ⟨t,w⟩
  obtain ⟨v,rfl⟩ := hf w
  exact ⟨(t,v),rfl⟩

theorem lift_plane (f : V →ₗ[ZMod p] W) :
    (standard (ZMod p) W).plane.comap (liftMap p f) = (standard (ZMod p) V).plane := by
  ext x
  rfl

abbrev direction (U : Submodule (ZMod p) V) := LinearMap.ker (liftMap p U.mkQ)

theorem mem_direction (U : Submodule (ZMod p) V) (x : ZMod p × V) :
    x ∈ direction p U ↔ x.1 = 0 ∧ x.2 ∈ U := by
  rw [direction,LinearMap.mem_ker,LinearMap.prodMap_apply,Prod.ext_iff]
  change x.1 = 0 ∧ U.mkQ x.2 = 0 ↔ _
  rw [Origin.code_zero]

theorem into_plane (U : Submodule (ZMod p) V) :
    direction p U ≤ (standard (ZMod p) V).plane := fun x hx => ((mem_direction p U x).mp hx).1

def liftDirection (U : Submodule (ZMod p) V) : U ≃ₗ[ZMod p] direction p U where
  toFun v := ⟨(0,v.val),(mem_direction p U _).mpr ⟨rfl,v.property⟩⟩
  invFun w := ⟨w.val.2,((mem_direction p U w.val).mp w.property).2⟩
  left_inv _ := rfl
  right_inv w := Subtype.ext (Prod.ext ((mem_direction p U w.val).mp w.property).1.symm rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (zero_add _).symm rfl)
  map_smul' r _ := Subtype.ext (Prod.ext (smul_zero r).symm rfl)

theorem direction_dim (U : Submodule (ZMod p) V) :
    finrank (ZMod p) (direction p U) = finrank (ZMod p) U := (liftDirection p U).finrank_eq.symm

theorem parameter_mem (U : Submodule (ZMod p) V) (v : V) :
    parameter p V v ∈ (standard (ZMod p) V).inside (direction p U) ↔ v ∈ U := by
  change ((0 : ZMod p),v) ∈ direction p U ↔ _
  rw [mem_direction]
  exact and_iff_right rfl

def pushShift (s : Flags.Flat.Shift G V) (f : V →ₗ[ZMod p] W) : Flags.Flat.Shift G W where
  move g := f (s.move g)
  add g k := by rw [s.add,map_add]

variable [Finite V] [Finite W]

def projection (U : Submodule (ZMod p) V) :
    (standard (ZMod p) V).smaller R (direction p U) ≃ₗ[R] M p R (V ⧸ U) :=
  descend R (lift_surjective p U.mkQ_surjective) rfl (lift_plane p U.mkQ)

def rename (e : V ≃ₗ[ZMod p] W) : M p R V ≃ₗ[R] M p R W :=
  descend R (lift_surjective p e.surjective)
    (show LinearMap.ker (liftMap p e.toLinearMap) = ⊥ from LinearMap.ker_eq_bot.mpr (by
      intro x y he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      exact Prod.ext hx (e.injective hy)))
    (lift_plane p e.toLinearMap)

end Affine

end
end CommutingLifts.LieVertices.Relative
