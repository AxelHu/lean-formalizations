module
public import CommutingLifts.LieVerticesAffineSource

/-!
# The affine module for an elementary abelian group, including the trivial group
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual FlagAction
namespace Source

variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]

structure Elementary (G : Type) [Group G] (p : ℕ) : Prop where
  comm : ∀ x y : G, x*y = y*x
  exponent : ∀ x : G, x^p = 1

namespace Elementary

variable (h : Elementary G p)

omit [Fintype G] [Fact p.Prime] in
include h in
theorem pgroup : IsPGroup p G := fun g => ⟨1,by rw [pow_one,h.exponent]⟩

@[instance_reducible] def abelian : CommGroup G :=
  { (inferInstance : Group G) with mul_comm := h.comm }

@[instance_reducible] def vector :
    letI := h.abelian
    Module (ZMod p) (Additive G) :=
  letI := h.abelian
  AddCommGroup.zmodModule (fun x => congrArg Additive.ofMul (h.exponent x.toMul))

abbrev action :
    letI := h.abelian
    Flags.Flat.Shift G (Additive G) :=
  letI := h.abelian
  ⟨Additive.ofMul,fun _ _ => rfl⟩

variable (K : Type) [Field K] [CharP K p]

abbrev rep :=
  letI := h.abelian
  letI := h.vector
  h.action.homology (p := p) K

abbrev affine := (h.rep K).asModule

theorem indecomposable :
    Indecomposable (MonoidAlgebra K G) (h.affine K) ∧ Vertex K (⊤ : Subgroup G) (h.affine K) := by
  let := h.abelian
  let := h.vector
  exact h.action.affine_cap K ⟨fun _ _ e => congrArg Additive.toMul e,
    fun y => ⟨y.toMul,rfl⟩⟩ h.pgroup

theorem endo :
    EndoPermutation K (⊤ : Subgroup G) (h.affine K) := by
  let := h.abelian
  let := h.vector
  exact h.action.affine_endo K (h.pgroup.to_subgroup ⊤)

end Elementary
end Source

end LieVertices

end
end CommutingLifts
