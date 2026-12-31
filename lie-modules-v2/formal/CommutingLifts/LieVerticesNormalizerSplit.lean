module
public import CommutingLifts.LieVerticesFixedNaturality

/-!
# Equivariant factorization of the actual fixed cohomology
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

variable [Fintype X] [Fintype G] (K : Type) [Field K] {p : ℕ}

open Actual

def brick (a : X) (s : Supported P X p) (y : Sections P X) (x : OrbitCoh K P X)
    (v : Building K P) : StableCoh K P X :=
  Cut.pair (leftSide K y x) (rightSide K a s y v)

theorem brick_natural (g : NormGroup P) (a : X) (s : Supported P X p) (y : Sections P X)
    (x : OrbitCoh K P X) (v : Building K P) :
    Send.byIso K (stable X g) (stable X g).map_bot (stable X g).map_top
      (brick K a s y x v) =
    brick K a s (permute P X g y) (lowerAction K P X (slots P X g) x)
      (upperAction K P (P.normalizerMonoidHom g) v) := by
  refine (Send.byIso_pair (stable X g)
    (show stable X g y.val = (permute P X g y).val from rfl)
    (leftSide K y x) (rightSide K a s y v) (stable X g).map_bot (stable X g).map_top).trans ?_
  exact congrArg₂ (fun u w => Cut.pair u w) (left_action K g y x) (right_action K g y a s v)

/-- On the untwisted local cohomology, the action of a normalizer element separates
    into the permutation of sections, the permutation of orbits and conjugation on P. -/
theorem factorization [Fact p.Prime] [CharP K p] (grp : IsPGroup p P) (a : X)
    (s : Supported P X p) :
    ∃ e : Bundle K P X ≃ₗ[K] localSpace K P X,
      ∀ (g : NormGroup P) (y : Sections P X) (x : OrbitCoh K P X) (v : Building K P),
        rhoLocal K grp X (toWeyl P g) (e (Pi.single y (x ⊗ₜ[K] v))) =
          e (Pi.single (permute P X g y) ((lowerAction K P X (slots P X g) x)
            ⊗ₜ[K] (upperAction K P (P.normalizerMonoidHom g) v))) := by
  obtain ⟨c,hc⟩ := factors K grp a s
  refine ⟨c.trans (fixedMap K P X),fun g y x v => ?_⟩
  simp only [LinearEquiv.trans_apply,hc]
  exact (moved K grp g (brick K a s y x v)).trans
    (congrArg (fixedMap K P X) (brick_natural K g a s y x v))

end Normal
end Flags.Partition

end LieVertices

end
end CommutingLifts
