module
public import CommutingLifts.LieVerticesTateComponents
public import CommutingLifts.LieVerticesHigherLocalTransfer

/-!
# Tate factors pass through twists, direct sums, and prime-to-characteristic transfer.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Norms Higher
namespace TransferZero

variable {R G I A : Type} [CommRing R] [Group G] [Fintype G] [AddCommGroup A] [Module R A]
    {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {ρ : Rep R G A} {σ : ∀ i, Rep R G (N i)} (D : Components ρ σ)

omit [Fintype G] in
def weighted (χ : G →* Rˣ) : Components (twist ρ χ) (fun i => twist (σ i) χ) where
  e := D.e
  move g x i := by
    change D.e ((↑((χ g)⁻¹) : R) • ρ g x) i = (↑((χ g)⁻¹) : R) • σ i g (D.e x i)
    rw [map_smul,Pi.smul_apply,D.move]

variable {q : R}

include D in
theorem family [Finite I] (h : ∀ i, HasFactors q q (Tate (σ i))) :
    HasFactors q q (Tate ρ) :=
  (HasFactors.family (A := fun i => Tate (σ i)) h).ofEquiv (factors D)

theorem summand [IsLocalRing R] (P : Subgroup G) (hi : IsUnit (P.index : R))
    (h : HasFactors q q (Tate (sub ρ P))) : HasFactors q q (Tate ρ) := by
  obtain ⟨r,hr⟩ := Norms.retract ρ P hi
  exact h.retract ⟨res ρ P,r,hr⟩

theorem none (h : fixed ρ ≤ ρ.norm.range) : HasFactors q q (Tate ρ) := by
  let _ : Subsingleton (Tate ρ) :=
    ⟨fun x y => ((surj_iff ρ).mp h x).trans ((surj_iff ρ).mp h y).symm⟩
  exact HasFactors.empty

end TransferZero

end LieVertices

end
end CommutingLifts
