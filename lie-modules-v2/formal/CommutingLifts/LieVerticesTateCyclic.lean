module
public import CommutingLifts.LieVerticesTateFactors
public import CommutingLifts.LieVerticesHigherProfile
public import CommutingLifts.LieVerticesChartTransferPrincipal

/-!
# A principal norm image gives repeated copies of one scalar quotient.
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

open Cohomology Cohomology.Adjacent
open scoped Pointwise

theorem inside {q : R} (h : ρ.norm.range = q • fixed ρ) :
    Norms.image ρ = multiples q (box R ↥(fixed ρ)) := by
  ext x
  change x.val ∈ ρ.norm.range ↔ ∃ y : fixed ρ, q • y = x
  rw [h,Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,rfl⟩

def scalar {q : R} (h : ρ.norm.range = q • fixed ρ) :
    Tate ρ ≃ₗ[R] Reduction q (fixed ρ) :=
  Submodule.quotEquivOfEq _ _ (inside h)

omit [Fintype G] in
theorem free [Free R A] [Module.Finite R A] (q : R) :
    HasFactors q q (Reduction q A) := by
  let b := Free.chooseBasis R A
  let e := (reduceEquiv q b.equivFun).trans (splitQuotient _ _)
  exact (HasFactors.family (A := fun _ : Free.ChooseBasisIndex R A => Reduction q R)
    (fun _ => HasFactors.first)).ofEquiv e

theorem uniform [Free R (fixed ρ)] [Module.Finite R (fixed ρ)]
    {q : R} (h : ρ.norm.range = q • fixed ρ) :
    HasFactors q q (Tate ρ) :=
  (free (A := ↥(fixed ρ)) q).ofEquiv (scalar h)

end TransferZero

end LieVertices

end
end CommutingLifts
