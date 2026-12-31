module
public import CommutingLifts.LieVerticesRelativeFactorAction

/-!
# The stabilizing translations on the integral fixed lattice
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V W : Type} [Group G]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W]

open scoped Flags.Flat.Shift

variable [Finite V] [Finite W]


open TensorProduct

variable (U : Submodule (ZMod p) V)

theorem norm_commutes (v : V) (x : M p R V) :
    translation p R v (norm p R U x) = norm p R U (translation p R v x) := by
  let := Fintype.ofFinite U
  rw [norm_sum,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  apply sum_congr rfl
  intro u _
  change translation p R v (translation p R u.val x) = translation p R u.val (translation p R v x)
  rw [← translation_add,← translation_add,add_comm]

theorem stable (v : V) (x : M p R V) (hx : x ∈ fixed p R U) :
    translation p R v x ∈ fixed p R U := by
  rw [fixed_iff] at hx ⊢
  intro u
  rw [← translation_add,add_comm,translation_add,hx u]

def fixedRep (s : Flags.Flat.Shift G V) : Representation R G (fixed p R U) where
  toFun g := ((rep p R s g).comp (fixed p R U).subtype).codRestrict _ fun x =>
    stable p R U (s.move g⁻¹) x.val x.property
  map_one' := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (map_one (rep p R s)) x.val)
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (map_mul (rep p R s) g k) x.val)

theorem fixedRep_apply (s : Flags.Flat.Shift G V) (g : G) (x : fixed p R U) :
    (fixedRep p R U s g x).val = rep p R s g x.val := rfl

theorem value_eq {A : Type} [AddCommGroup A] [Module R A] {S T : Submodule R A}
    (h : S = T) (x : S) : (LinearEquiv.ofEq S T h x).val = x.val := by
  subst T
  rfl

theorem fixedFactors_action (s : Flags.Flat.Shift G V) (g : G) (x : fixed p ℤ U) :
    fixedFactors p U (fixedRep p ℤ U s g x) =
      TensorProduct.map (rep p ℤ (pushShift p s U.mkQ) g)
        (LinearMap.id (M := ↥(relative ℤ U))) (fixedFactors p U x) := by
  let e := LinearEquiv.ofEq _ _ (integral p U).symm
  have he : e (fixedRep p ℤ U s g x) = normTranslation p ℤ U (s.move g⁻¹) (e x) := by
    apply Subtype.ext
    rw [normTranslation_apply]
    unfold e
    rw [value_eq,value_eq]
    rfl
  change normFactors p ℤ U (e _) = TensorProduct.map _ _ (normFactors p ℤ U (e x))
  rw [he,factor_rep]

end Affine

end
end CommutingLifts.LieVertices.Relative
