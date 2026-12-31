module
public import CommutingLifts.LieVerticesBundleAction

/-!
# Embedding each local Weyl group in the Weyl group of the induced problem
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Bundle

variable {G X K : Type} [Group G] {P V : Subgroup G}
variable (i : fixedPoints V (G ⧸ P))

def back : P →* G where
  toFun h := rep i.val * h.val * (rep i.val)⁻¹
  map_one' := by simp
  map_mul' h g := by rw [Subgroup.coe_mul]; group

theorem back_mem (h : P) : back i h ∈ V ↔ h ∈ seen i := by
  constructor
  · intro hh
    refine ⟨⟨_,hh⟩,?_⟩
    apply Subtype.ext
    rw [change_val]
    simp only [back,MonoidHom.coe_mk,OneHom.coe_mk]
    group
  · rintro ⟨v,rfl⟩
    change rep i.val * (change i v).val * (rep i.val)⁻¹ ∈ V
    rw [change_val,mul_inv_cancel_left,mul_inv_cancel_right]
    exact v.property

def intoNormalizer : NormGroup (seen i) →* NormGroup V where
  toFun h := ⟨back i h.val,by
    apply Subgroup.mem_normalizer_iff.mpr
    intro g
    constructor
    · intro hg
      obtain ⟨t,ht,hg'⟩ : ∃ t : P, t ∈ seen i ∧ back i t = g := by
        refine ⟨change i ⟨g,hg⟩,⟨⟨g,hg⟩,rfl⟩,?_⟩
        change rep i.val * (change i _).val * (rep i.val)⁻¹ = g
        rw [change_val,mul_inv_cancel_left,mul_inv_cancel_right]
      rw [← hg',← map_mul,← map_inv,← map_mul,back_mem]
      exact (Subgroup.mem_normalizer_iff.mp h.property _).mp ht
    · intro hg
      let v : V := ⟨_,hg⟩
      have hv : change i v ∈ seen i := ⟨v,rfl⟩
      have hi := (Subgroup.mem_normalizer_iff''.mp h.property _).mp hv
      rw [← back_mem,map_mul,map_mul,map_inv] at hi
      have e : back i (change i v) = v.val := by
        change rep i.val * (change i v).val * (rep i.val)⁻¹ = _
        rw [change_val,mul_inv_cancel_left,mul_inv_cancel_right]
      rw [e] at hi
      change (back i h.val)⁻¹ * (back i h.val * g * (back i h.val)⁻¹) * back i h.val ∈ V at hi
      rwa [← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] at hi⟩
  map_one' := Subtype.ext (map_one (back i))
  map_mul' _ _ := Subtype.ext (map_mul (back i) _ _)

def intoWeyl : Weyl (seen i) →* Weyl V :=
  QuotientGroup.map _ _ (intoNormalizer i) (by
    intro h hh
    exact (back_mem i h.val).mpr hh)

theorem intoWeyl_injective : Function.Injective (intoWeyl i) := by
  intro x y e
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  apply QuotientGroup.eq.mpr
  change a.val⁻¹ * b.val ∈ seen i
  rw [← back_mem,map_mul,map_inv]
  exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp
    (show (↑(intoNormalizer i a) : Weyl V) = ↑(intoNormalizer i b) from e))

end Bundle

end LieVertices

end
end CommutingLifts
