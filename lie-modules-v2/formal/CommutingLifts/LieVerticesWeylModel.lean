module
public import CommutingLifts.LieVerticesGridCoordinates
public import CommutingLifts.LieVerticesNormalizerSplit

/-!
# Action of the Weyl group on each section summand of the actual local module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Actual Equiv
namespace Flags.Partition
open scoped Symmetry
namespace Normal
variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ}

open scoped TensorProduct
variable [Fintype X] (K : Type) [Field K] [Fact p.Prime] [CharP K p]
    (grp : IsPGroup p P) (a : X) (s : Supported P X p)

include a in
theorem weylModel :
    ∃ e : Bundle K P X ≃ₗ[K] localSpace K P X,
      ∀ (g : Weyl P) (y : Sections P X) (x : OrbitCoh K P X) (v : Building K P),
        rhoLocal K grp X g (e (Pi.single y (x ⊗ₜ[K] v))) =
          e (Pi.single (onSections P g y) ((lowerAction K P X (onSlots P g) x)
            ⊗ₜ[K] (upperAction K P (linear s g) v))) := by
  obtain ⟨e,he⟩ := factorization K grp a s
  refine ⟨e,?_⟩
  intro g y x v
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective g
  exact he u y x v

end Normal
end Flags.Partition

end LieVertices

end
end CommutingLifts
