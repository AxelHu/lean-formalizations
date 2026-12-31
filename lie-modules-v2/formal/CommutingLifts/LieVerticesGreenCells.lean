module
public import CommutingLifts.LieVerticesBundleFunctions
public import CommutingLifts.LieVerticesBundleLocal

/-!
# Induced cells in group coordinates, with their commuting right action.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green
namespace Cells

variable {G X K : Type} [Group G] {P : Subgroup G} [MulAction P X]
open Bundle

def position (P : Subgroup G) [MulAction P X] (g : G) (x : X) : Cell P X :=
  ⟨g,(offset P g)⁻¹ • x⟩

theorem position_rep (i : G ⧸ P) (x : X) :
    position P (rep i) x = ⟨i,x⟩ := by
  have h : offset P (rep i) = 1 := Subtype.ext (by simp [offset])
  rw [position,h,inv_one,one_smul,rep_mk]

theorem position_mul (g : G) (p : P) (x : X) :
    position P (g*p.val) x = position P g (p • x) := by
  rw [position,position,offset_mul,_root_.mul_inv_rev,inv_inv,mul_smul,
    QuotientGroup.mk_mul_of_mem _ p.property]

theorem position_left (g h : G) (x : X) :
    position P (g*h) x = g • position P h x := by
  have eq : (offset P (g*h))⁻¹ = twist g (h : G ⧸ P) * (offset P h)⁻¹ := by
    apply Subtype.ext
    change ((g*h)⁻¹ * rep ((g*h : G) : G ⧸ P))⁻¹ =
      (rep ((g*h : G) : G ⧸ P))⁻¹ * (g * rep (h : G ⧸ P)) * (h⁻¹ * rep (h : G ⧸ P))⁻¹
    group
  rw [position,position,eq,mul_smul]
  rfl

structure Turn (h : NormGroup P) (X : Type) [MulAction P X] where
  τ : Equiv.Perm X
  compat : ∀ p : P, ∀ x, τ (p • x) = (P.normalizerMonoidHom h p) • τ x

variable {h : NormGroup P}
namespace Turn

variable (b : Turn h X)

def send (v : Cell P X) : Cell P X := position P (rep v.slot*h.val⁻¹) (b.τ v.label)

theorem send_pos (g : G) (x : X) :
    b.send (position P g x) = position P (g*h.val⁻¹) (b.τ x) := by
  let p := offset P g
  have e : rep (g : G ⧸ P) * h.val⁻¹ = g*h.val⁻¹*(P.normalizerMonoidHom h p).val := by
    change _ = g*h.val⁻¹*(h.val*(g⁻¹*rep (g : G ⧸ P))*h.val⁻¹)
    group
  change position P (rep (g : G ⧸ P)*h.val⁻¹) (b.τ (p⁻¹ • x)) = _
  rw [e,position_mul,b.compat,map_inv,smul_inv_smul]

theorem send_commute (g : G) (v : Cell P X) : b.send (g • v) = g • b.send v := by
  obtain ⟨i,x⟩ := v
  rw [← position_rep,← position_left,send_pos,send_pos,mul_assoc,position_left]

theorem onto : Function.Surjective b.send := by
  rintro ⟨i,x⟩
  refine ⟨position P (rep i*h.val) (b.τ.symm x),?_⟩
  rw [send_pos,mul_inv_cancel_right,b.τ.apply_symm_apply,position_rep]

def permute [Finite G] [Finite X] : Equiv.Perm (Cell P X) := by
  let : Fintype G := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  exact Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr b.onto,b.onto⟩

end Turn
end Cells
end Green

end LieVertices

end
end CommutingLifts
