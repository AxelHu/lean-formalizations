module
public import CommutingLifts.LieVerticesComplexIso
public import CommutingLifts.LieVerticesChainModel
public import CommutingLifts.LieVerticesFixedTransport

/-!
# A lattice description identifies group-algebra modules on residual chain homology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual FlagAction Matrix MulAction
namespace Flags.Symmetry

variable {G D B : Type} [Group G] [Lattice D] [BoundedOrder D] [Fintype D]
  [Lattice B] [BoundedOrder B] [Fintype B] [Symmetry G D]
  {P : Subgroup G} [Symmetry (Weyl P) B]
  {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [CharP K p] (grp : IsPGroup p P)
  (e : B ≃o stable P D)

theorem residual_module
    (comm : ∀ (g : NormGroup P) i, relabel g.val (embedding e i) =
      embedding e (relabel (toWeyl P g) i)) :
    Nonempty ((chains K B (Weyl P)).asModule ≃ₗ[MonoidAlgebra K (Weyl P)]
      (fixedChains K grp D).asModule) := by
  have ha := boundaries_fixed (G := G) (D := D) K
  have hb := boundaries_fixed (G := Weyl P) (D := B) K
  exact Move.equivalent (d := (mat B K)ᵀ) (b := restriction P (mat D K)ᵀ)
    (toPermHom (Weyl P) (Full B)) (weylHom P (Full D)) hb (weyl_entries ha)
    (Morse.Matching.transpose_sq (square K _ _))
    (restricted_square grp ha (Morse.Matching.transpose_sq (square K _ _))) (lift e)
    (fun i j => lift_mat e K j i) (fun g => by
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
      exact lifted e g (relabel (toWeyl P g)) (comm g))

end Flags.Symmetry

end LieVertices

end
end CommutingLifts
