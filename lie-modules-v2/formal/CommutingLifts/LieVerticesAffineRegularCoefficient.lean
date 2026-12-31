module

public import CommutingLifts.LieVerticesAffineRegularExtension
public import CommutingLifts.LieVerticesRelativeExtensionMap

/-!
# Coefficientwise base change on the two chamber modules
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module OrderDual Relative.Primal

namespace Change

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P] [Fintype P]
    (S : Type) [CommRing S]

def building (H : P) : B ℤ H →ₗ[ℤ] B S H :=
  AddMonoidHom.toIntLinearMap
    { toFun v := ⟨fun a => (v.val a : S),by
        have hv : Interior H ⊥ v.val := v.property
        refine ⟨fun a hn => hv.support (fun he => hn (by simp [he])),?_⟩
        intro a x b
        rw [← Int.cast_sum,hv.panel,Int.cast_zero]⟩
      map_zero' := Subtype.ext (funext fun _ => Int.cast_zero)
      map_add' _ _ := Subtype.ext (funext fun _ => Int.cast_add _ _) }

theorem building_at (H : P) (v : B ℤ H) (a : List P) :
    (building S H v).val a = (v.val a : S) := rfl

theorem building_col {H z : P} (c : Col H z) (v : B ℤ H) :
    col S c (building S H v) = building S c.val (col ℤ c v) := by
  apply Subtype.ext
  funext a
  change rear c.val (fun t => (v.val (t ++ [H]) : S)) a =
    ((rear c.val (fun t => v.val (t ++ [H])) a : ℤ) : S)
  by_cases ha : Relative.Inside c.val a <;> simp [rear,ha]

theorem building_base (H : P) : IsBaseChange S (building S H) := by
  generalize hd : dim H = n
  induction n generalizing H with
  | zero =>
    refine (IsBaseChange.iff_of_equiv_comm (f' := Algebra.linearMap ℤ S)
      (emptyB ℤ hd) (emptyB S hd) ?_).mpr (IsBaseChange.linearMap _ _)
    exact LinearMap.ext fun _ => rfl
  | succ n ih =>
    have hn : ¬H ≤ ⊥ := fun he => Nat.succ_ne_zero n
      (hd.symm.trans (dim_bot.mpr (le_bot_iff.mp he)))
    obtain ⟨z,he,hz,_⟩ := Geometry.atom hn
    have hb := MapInduce.base_pi (S := S)
      (M := fun c : Col H z => ↥(B ℤ c.val)) (N := fun c => ↥(B S c.val))
      (f := fun c => building S c.val)
      (fun c => ih c.val (Nat.succ.inj (c.property.1.gap.symm.trans hd)))
    refine (IsBaseChange.iff_of_equiv_comm (cols ℤ hz he) (cols S hz he) ?_).mpr hb
    exact LinearMap.ext fun v => funext fun c => (building_col S c v).symm

variable (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V]

open scoped Relative.Affine

theorem affine_base : IsBaseChange S (Relative.Affine.reduce p S V) := by
  let e := Relative.Affine.coordinates p V
  let := e.finite
  refine (IsBaseChange.iff_of_equiv_comm (e.coords ℤ ℤ) (e.coords S S) ?_).mpr
    (cast_base S e.Index)
  apply LinearMap.ext
  intro f
  funext i
  exact (Relative.Affine.reduce_at p S f _).symm

end Change

end
end CommutingLifts.LieVertices.AffineRegular
