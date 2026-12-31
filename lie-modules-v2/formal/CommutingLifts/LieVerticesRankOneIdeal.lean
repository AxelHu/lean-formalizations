module
public import CommutingLifts.LieVerticesPolytabloidRanks

/-!
# A two-sided rank-one criterion for simplicity
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

open Module

variable {A V : Type} [Ring A] [AddCommGroup V] [Module A V]

/-- Additive and two-sided closure. Only the forward implication is needed. -/
inductive Wrap (a : A) : A → Prop
  | start : Wrap a a
  | add {b c : A} : Wrap a b → Wrap a c → Wrap a (b+c)
  | sandwich (u v : A) {b : A} : Wrap a b → Wrap a (u*b*v)

variable {a b : A}

theorem Wrap.kills (h : Wrap a b) {x : V} (hx : ∀ u : A, a • (u • x) = 0) :
    ∀ u : A, b • (u • x) = 0 := by
  induction h with
  | start => exact hx
  | add _ _ h₁ h₂ => intro u; rw [add_smul, h₁, h₂, add_zero]
  | sandwich u v _ ih =>
    intro w
    rw [mul_smul, mul_smul, ← mul_smul v w, ih, smul_zero]

theorem Wrap.hits (h : Wrap a b) {x : V} (hx : ∀ y : V, ∃ u : A, u • x = a • y) :
    ∀ y : V, ∃ u : A, u • x = b • y := by
  induction h with
  | start => exact hx
  | add _ _ h₁ h₂ =>
    intro y
    obtain ⟨u,hu⟩ := h₁ y
    obtain ⟨v,hv⟩ := h₂ y
    exact ⟨u+v,by rw [add_smul, add_smul, hu, hv]⟩
  | sandwich u v _ ih =>
    intro y
    obtain ⟨w,hw⟩ := ih (v • y)
    exact ⟨u*w,by rw [mul_smul, hw, mul_smul, mul_smul]⟩

/-- A rank-one action whose two-sided ideal contains a bijective action
makes every nonzero vector cyclic. -/
theorem Wrap.simple (K : Type) [Field K] [Algebra K A] [Module K V]
    [IsScalarTower K A V] [Nontrivial V]
    (h : Wrap a b) (hr : finrank K (Algebra.lsmul K K V a).range = 1)
    (hb : Function.Bijective (fun v : V => b • v)) : IsSimpleModule A V := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, ?_⟩
  intro x hx y
  obtain ⟨z,rfl⟩ := hb.2 y
  obtain ⟨v,hv⟩ : ∃ v : A, a • (v • x) ≠ 0 := by
    by_contra! hn
    have h0 := h.kills hn 1
    rw [one_smul] at h0
    exact hx (hb.1 (h0.trans (smul_zero b).symm))
  apply h.hits (x := x) _ z
  intro w
  let L := Algebra.lsmul K K V a
  let p : L.range := ⟨a • (v • x), v • x, rfl⟩
  have hp : p ≠ 0 := fun e => hv (congrArg Subtype.val e)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' p hp).mp hr ⟨a • w,w,rfl⟩
  exact ⟨c • (a*v), by rw [smul_assoc, mul_smul]; exact congrArg Subtype.val hc⟩

end Packed

end LieVertices

end
end CommutingLifts
