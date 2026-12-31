module
public import CommutingLifts.LieVerticesQuotientChains

/-!
# Dimensions and local comparison for the affine homology module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Flags.Flat Flags.Flat.Shift
namespace Source.Elementary
variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
  (h : Elementary G p) (K : Type) [Field K] [CharP K p]

omit [Fintype G] [Fact p.Prime] in
theorem regular :
    letI := h.abelian
    Function.Bijective h.action.move :=
  ⟨fun _ _ e => congrArg Additive.toMul e, fun y => ⟨y.toMul,rfl⟩⟩

omit [CharP K p] in
theorem dimension : finrank K (h.affine K) = size p (height p G) := by
  let := h.abelian
  let := h.vector
  exact (h.action.homology_size (p := p) K).trans (congrArg (size p)
    (h.action.shift_rank h.regular))

theorem at_subgroup (P : Subgroup G) :
    letI := h.abelian
    letI := h.vector
    let Y := h.action.localHomology K (h.pgroup.to_subgroup P)
    Nonempty (Model K P (h.affine K) Y.asModule) ∧
        finrank K Y.asModule = size p (height p G - height p P) ∧
        Nonempty ((h.action.below P (p := p) K).asModule ≃ₗ[MonoidAlgebra K (Weyl P)]
          Y.asModule) := by
  let := h.abelian
  let := h.vector
  exact ⟨h.action.affine_model K (h.pgroup.to_subgroup P),
    h.action.residual_size P h.regular K (h.pgroup.to_subgroup P),
    h.action.quotient_chains K (h.pgroup.to_subgroup P)⟩

end Source.Elementary

end LieVertices

end
end CommutingLifts
