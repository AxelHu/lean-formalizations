module

public import CommutingLifts.LieVerticesLocalSplitFieldBase
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Change to the prime field automatically reflects units over a local ring
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

variable {R G A B : Type} [CommRing R] [IsLocalRing R] [Group G]
    {p : ℕ} [Fact p.Prime] [Algebra R (ZMod p)]
    [AddCommGroup A] [Module R A] [Free R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module (ZMod p) B] [IsScalarTower R (ZMod p) B]
    {ρ : Representation R G A} {σ : Representation (ZMod p) G B}
    {f : A →ₗ[R] B} (hf : IsBaseChange (ZMod p) f)
    (ha : ∀ t x, f (ρ t x) = σ t (f x))
    (h : Actual.Indecomposable (MonoidAlgebra (ZMod p) G) σ.asModule)

theorem to_prime_field (R : Type) [CommRing R] [IsLocalRing R] (p : ℕ)
    [Fact p.Prime] [Algebra R (ZMod p)] : IsLocalHom (algebraMap R (ZMod p)) := by
  apply IsLocalHom.of_surjective
  intro x
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨n,map_intCast _ _⟩

include hf ha h in
theorem of_prime_field : Local ρ := by
  let := to_prime_field R p
  exact of_field hf ha h

include hf ha h in
theorem prime_field_indecomposable :
    Actual.Indecomposable (MonoidAlgebra R G) ρ.asModule := by
  let := to_prime_field R p
  exact base_indecomposable hf ha h

include hf ha h in
theorem prime_field_ring :
    IsLocalRing (Module.End (MonoidAlgebra R G) ρ.asModule) := by
  let := to_prime_field R p
  exact base_ring hf ha h

end
end CommutingLifts.LieVertices.LocalSplit
