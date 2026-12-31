module
public import CommutingLifts.LieVerticesLadderPassage
public import CommutingLifts.LieVerticesHigherIntegralFirst

/-!
# Fixed lattices are saturated and their rank can be read over the rationals.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Smith MapLift
namespace LieLattice

variable {p : ℕ} [Fact p.Prime] {G A V : Type} [Group G] [AddCommGroup A]
    [Free ℤ A] [Module.Finite ℤ A] [AddCommGroup V]
    {ρ : Rep ℤ G A} {f : A →ₗ[ℤ] V}

omit [Module.Finite ℤ A] in
theorem fixed_pure (ρ : Rep ℤ G A) : Saturated (fixedSub ρ) := by
  apply saturated_iff.mpr
  intro x k hk hx
  apply (fixed_mem _ _).mpr
  intro g
  have e := (fixed_mem ρ _).mp hx g
  rw [map_smul] at e
  exact smul_right_injective A hk e

theorem fixed_rank [Module ℚ V] {τ : Rep ℚ G V} (h : Change ρ τ f) :
    finrank ℤ (fixedSub ρ) = finrank ℚ (fixedSub τ) := by
  have lift (x : A) : x ∈ fixedSub ρ ↔ f x ∈ fixedSub τ := by
    rw [fixed_mem,fixed_mem]
    constructor
    · exact fun hx g => (h.move g x).symm.trans (congrArg f (hx g))
    exact fun hx g => MapLift.injective h.toExtension ((h.move g x).trans (hx g))
  exact (rational_extension h.toExtension (fixed_pure ρ) lift).size

attribute [local instance] Residue.quotientModule

theorem red_rank :
    finrank (ZMod p) (Reduction (p : ℤ) A) = finrank ℤ A := by
  rw [(Residue.scalar p (Residue.free p (A := A))).finrank_eq,Module.finrank_pi,
    Fintype.card_fin]

end LieLattice

end LieVertices

end
end CommutingLifts
