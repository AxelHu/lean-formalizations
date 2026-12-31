module
public import CommutingLifts.LieVerticesStableHomFixed

/-!
# A single trace recovers every equivariant map to the group ring.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MonoidAlgebra Smith Norms
namespace StableHom

variable {R G M V : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (ρ : Representation R G M)

variable [Fintype G]

def transfer (σ : Representation R G V) (a : M →ₗ[R] V) : maps ρ σ :=
  ⟨(ρ.linHom σ).norm a,fun g => Representation.self_norm_apply _ g _⟩

theorem transfer_apply (σ : Representation R G V) (a : M →ₗ[R] V) (x : M) :
    (transfer ρ σ a).val x = ∑ g : G, σ g (a (ρ g⁻¹ x)) := by
  change (ρ.linHom σ).norm a x = _
  rw [norm_apply,LinearMap.sum_apply]
  rfl

def seed (f : Dual R M) : M →ₗ[R] A R G := f.smulRight (of R G 1)

def full (f : Dual R M) : maps ρ (regular R G) := transfer ρ _ (seed f)

theorem read_full (f : Dual R M) : read ρ (full ρ f) = f := by
  apply LinearMap.ext
  intro x
  change ((transfer ρ _ (seed f)).val x).coeff 1 = f x
  rw [transfer_apply,coeff_sum,_root_.sum_apply]
  simp [seed,regular_apply,of_apply,Finsupp.single_apply]

theorem full_read (a : maps ρ (regular R G)) : full ρ (read ρ a) = a :=
  read_injective ρ (read_full ρ _)

def evaluation : maps ρ (regular R G) ≃ₗ[R] Dual R M :=
  LinearEquiv.ofBijective (read ρ) ⟨read_injective ρ,fun f => ⟨full ρ f,read_full ρ f⟩⟩

end StableHom

end LieVertices

end
end CommutingLifts
