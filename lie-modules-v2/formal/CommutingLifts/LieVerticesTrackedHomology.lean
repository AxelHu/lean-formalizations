module
public import CommutingLifts.LieVerticesFlagScalar
public import CommutingLifts.LieVerticesChainModel

/-!
# Canonical choices of coordinates in a tracked comparison.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual MulAction
namespace FlagAction
open Cancellation

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X] [Field K]

attribute [local instance] action

variable {d : Matrix X X K} {P : Subgroup G} [Fintype G]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
    (hd : ∀ (g : G) i j, d (g • i) (g • j) = d i j) (sq : d*d = 0)

theorem homology_tracked {w : X → ℤ} (hw : ∀ (g : P) i, w (g • i) = w i)
    (step : Step w d) (loc : ∀ Q ≤ P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n) :
    ∃ c : Model K P (outer hd sq).asModule (inner hp hd sq).asModule,
      Tracks hp hd sq (outer hd sq).asModuleEquiv.symm (inner hp hd sq).asModuleEquiv.symm c := by
  refine tracked hp hd sq _ _ ?_ ?_ hw step loc
  · exact fun g => ⟨1,one_ne_zero,by
      rw [one_smul]
      exact rho_read (toPermHom G X) hd sq g⟩
  · exact fun g => ⟨1,one_ne_zero,by
      rw [one_smul]
      exact rho_read (weylHom P X) (weyl_entries hd) (restricted_square hp hd sq)
        (toWeyl P g)⟩

end FlagAction

namespace Flags.Symmetry
open FlagAction

variable {D G : Type} [Lattice D] [BoundedOrder D] [Fintype D] [Group G]
    [Symmetry G D] (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {P : Subgroup G} (hp : IsPGroup p P) [Fintype G]
    (all : ∀ Q ≤ P, Admits (stable Q D))

include all in
theorem chain_tracked :
    ∃ c : Model K P (chains K D G).asModule (fixedChains K hp D).asModule,
      Tracks hp (boundaries_fixed (G := G) K) (Morse.Matching.transpose_sq (square K _ _))
        (chains K D G).asModuleEquiv.symm (fixedChains K hp D).asModuleEquiv.symm c := by
  apply homology_tracked hp (boundaries_fixed (G := G) K) _
    (fun g : P => fun i => congrArg (fun t => - -t) (grades g.val i)) (chain_step K)
  intro Q le
  obtain ⟨a,n,h⟩ := all Q le
  exact ⟨_,fixed_homology K (hp.to_le le) a h⟩

end Flags.Symmetry

end LieVertices

end
end CommutingLifts
