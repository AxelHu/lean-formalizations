module
public import CommutingLifts.LieVerticesRealize
public import CommutingLifts.LieVerticesAmbient

/-!
# Compute the same Brauer image on restriction to the normalizer.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual MulAction
namespace Green

variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A]
    (P : Subgroup G)

abbrev N := NormGroup P
abbrev E := P.subgroupOf (N P)

def identify : E P ≃* P := Subgroup.subgroupOfEquivOfLe (Subgroup.le_normalizer (H := P))

theorem small_restrict {x : A} (h : Small P x) : Small (E P) x := by
  obtain ⟨X,fX,aX,f,hf,h0,rfl⟩ := h
  exact ⟨X,fX,inferInstance,f,fun g => hf (identify P g),
    fun i hi => h0 i (fun g => hi ((identify P).symm g)),rfl⟩

theorem small_extend [Fintype G] {x : A} (h : Small (E P) x) : Small P x := by
  obtain ⟨X,fX,aX,f,hf,h0,rfl⟩ := h
  let _ : MulAction P X := MulAction.compHom _ (identify P).symm.toMonoidHom
  exact ambient_small (P := P) (f := f)
    (fun g => hf ((identify P).symm g)) (fun i hi => h0 i (fun g => hi (identify P g)))

def down : invariantRing (N P) A →+* invariantRing P A where
  toFun x := ⟨x.val,fun p => x.property ((identify P).symm p).val⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable [Fintype G]

def normal : invariantRing (N P) A →+* localRing P A where
  toFun x := ⟨br P (down P x),fun g =>
    congrArg (br P) (show conjugate g (down P x) = down P x from Subtype.ext (x.property g))⟩
  map_one' := Subtype.ext (map_one ((br P).comp (down P)))
  map_zero' := Subtype.ext (map_zero ((br P).comp (down P)))
  map_add' x y := Subtype.ext (map_add ((br P).comp (down P)) x y)
  map_mul' x y := Subtype.ext (map_mul ((br P).comp (down P)) x y)

theorem normal_restrict (x : invariantRing G A) :
    normal P (restrict (N P) x) = localize P x := rfl

theorem normal_zero (x : invariantRing (N P) A) :
    normal P x = 0 ↔ localize (E P) x = 0 := by
  have e : normal P x = 0 ↔ br P (down P x) = 0 :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have f : localize (E P) x = 0 ↔ br (E P) (restrict (E P) x) = 0 :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [e,f,br_zero,br_zero]
  exact ⟨small_restrict P,small_extend P⟩

end Green

end LieVertices

end
end CommutingLifts
