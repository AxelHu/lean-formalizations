module

public import CommutingLifts.LieVerticesSmithPowers

/-!
# The integral Lie lattice inside its p-local counterpart

Change the coefficients of the actual group ring. This intertwines
the two actions, preserves Dynkin products, and embeds their images.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Dynkin MonoidAlgebra Norms

variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G]

def localMap (G : Type) [Group G] : A ℤ G →+* A (Zp p) G :=
  mapRingHom G (Int.castRingHom (Zp p))

theorem localMap_injective : Function.Injective (localMap p G) := by
  let := zp_charZero p
  intro x y h
  ext g
  have hg := congrArg (fun z : A (Zp p) G => z.coeff g) h
  simp only [localMap,coeff_mapRingHom,Int.coe_castRingHom] at hg
  exact Int.cast_injective hg

theorem localMap_of (g : G) : localMap p G (of ℤ G g) = of (Zp p) G g := by
  unfold localMap
  rw [of_apply,of_apply,mapRingHom_single,map_one]

theorem localMap_initialProduct (n m : ℕ) :
    localMap p (Sn n) (initialProduct ℤ n m) = initialProduct (Zp p) n m := by
  induction m with
  | zero => exact map_one _
  | succ m ih =>
    rw [initialProduct,map_mul,ih,map_sub,map_one,localMap_of,initialProduct]

theorem localMap_element (n : ℕ) :
    localMap p (Sn n) (element ℤ n) = element (Zp p) n :=
  localMap_initialProduct p n (n-1)

variable (n : ℕ)

def localLie : integralLie n →ₗ[ℤ] ideal (element (Zp p) n) where
  toFun x := ⟨localMap p _ x.val,by
    obtain ⟨y,hy⟩ := x.property
    refine ⟨localMap p _ y,?_⟩
    change localMap p _ y * _ = _
    rw [← hy]
    change _ = localMap p _ (y * _)
    rw [map_mul,localMap_element]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_zsmul _ _ _)

theorem localLie_injective : Function.Injective (localLie p n) :=
  fun _ _ h => Subtype.ext (localMap_injective p (congrArg Subtype.val h))

theorem localLie_move (g : Sn n) (x : integralLie n) :
    localLie p n (lieRep ℤ n g x) = lieRep (Zp p) n g (localLie p n x) := by
  apply Subtype.ext
  change localMap p _ (of ℤ _ g * x.val) = of (Zp p) _ g * localMap p _ x.val
  rw [map_mul,localMap_of]

end
end CommutingLifts.LieVertices.Smith
