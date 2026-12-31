module
public import CommutingLifts.LieVerticesLocalFactors

/-!
# The normalizer permutes the orbit labels and the set of sections
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction FlagAction
namespace Flags.Partition
open scoped Symmetry TensorProduct
namespace Normal
variable {G X : Type} [Group G] [MulAction G X] {P : Subgroup G}

theorem conjugation (g : NormGroup P) (h : P) (x : X) :
    (P.normalizerMonoidHom g h) • (g.val • x) = g.val • (h • x) := by
  change (g.val*h.val*g.val⁻¹) • (g.val • x) = g.val • (h.val • x)
  simp [mul_smul]

theorem orbit (g : NormGroup P) {x y : X} (h : orbitRel P X x y) :
    orbitRel P X (g.val • x) (g.val • y) := by
  obtain ⟨u,rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
  exact orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨_,conjugation g u y⟩)

def slots (P : Subgroup G) (X : Type) [MulAction G X] :
    NormGroup P →* Equiv.Perm (Index P X) where
  toFun g := Quotient.congr (toPerm g.val)
    fun _ _ => ⟨orbit g,fun h => by
      simpa only [toPerm_apply,Subgroup.coe_inv,inv_smul_smul] using orbit g⁻¹ h⟩
  map_one' := by
    apply Equiv.ext
    intro i
    induction i using Quotient.inductionOn with | _ x =>
    exact congrArg (label P) (one_smul G x)
  map_mul' g h := by
    apply Equiv.ext
    intro i
    induction i using Quotient.inductionOn with | _ x =>
    exact congrArg (label P) (mul_smul g.val h.val x)

theorem on_label (g : NormGroup P) (x : X) :
    slots P X g (label P x) = label P (g.val • x) := rfl

def shift (g : NormGroup P) (r : Inv P X) : Inv P X :=
  pack (translate g.val r.val) (by
    intro h i j e
    have he : r.val (g.val⁻¹ • i) (g.val⁻¹ • j) := e
    change r.val (g.val⁻¹ • h • i) (g.val⁻¹ • h • j)
    have aux (x : X) : g.val⁻¹ • h • x =
        P.normalizerMonoidHom g⁻¹ h • (g.val⁻¹ • x) := (conjugation g⁻¹ h x).symm
    rw [aux,aux]
    exact move r _ he)

def stable (X : Type) [MulAction G X] (g : NormGroup P) : Inv P X ≃o Inv P X where
  toFun := shift g
  invFun := shift g⁻¹
  left_inv r := Subtype.ext (Setoid.ext fun i j => by
    change r.val (g.val⁻¹ • (g.val⁻¹)⁻¹ • i) (g.val⁻¹ • (g.val⁻¹)⁻¹ • j) ↔ _
    simp)
  right_inv r := Subtype.ext (Setoid.ext fun i j => by
    change r.val ((g.val⁻¹)⁻¹ • g.val⁻¹ • i) ((g.val⁻¹)⁻¹ • g.val⁻¹ • j) ↔ _
    simp)
  map_rel_iff' := (translate g.val).le_iff_le

theorem carries (g : NormGroup P) :
    stable X g (orbitPart P X) = orbitPart P X := by
  apply Subtype.ext
  refine Setoid.ext fun i j => ?_
  change orbitRel P X (g.val⁻¹ • i) (g.val⁻¹ • j) ↔ orbitRel P X i j
  exact ⟨fun h => by simpa using orbit g h,orbit g⁻¹⟩

def moveSection (g : NormGroup P) (y : Sections P X) : Sections P X := by
  refine ⟨stable X g y.val,?_,?_⟩
  · simpa only [map_sup,carries,OrderIso.map_top] using congrArg (stable X g) y.property.1
  · simpa only [map_inf,carries,OrderIso.map_bot] using congrArg (stable X g) y.property.2

def permute (P : Subgroup G) (X : Type) [MulAction G X] :
    NormGroup P →* Equiv.Perm (Sections P X) where
  toFun g := {
    toFun := moveSection g
    invFun := moveSection g⁻¹
    left_inv y := Subtype.ext ((stable X g).symm_apply_apply y.val)
    right_inv y := Subtype.ext ((stable X g).apply_symm_apply y.val) }
  map_one' := Equiv.ext fun y => Subtype.ext (Subtype.ext (Symmetry.identity (G := G) y.val.val))
  map_mul' g h := Equiv.ext fun y =>
    Subtype.ext (Subtype.ext (Symmetry.product g.val h.val y.val.val))

end Normal
end Flags.Partition

end LieVertices

end
end CommutingLifts
