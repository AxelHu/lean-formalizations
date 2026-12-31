module

public import CommutingLifts.LieVerticesLocalSplitRenumber

/-!
# Multiplicity bounds for arbitrary equivariant retracts
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

section
variable {R G I A T : Type} [CommRing R] [Group G] [Fintype I]
    [AddCommGroup A] [Module R A] [AddCommGroup T] [Module R T]
    {ρ : Representation R G A} {τ : Representation R G T}
    {P : I → Subgroup G} {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {σ : ∀ i, Representation R (P i) (M i)} {m : I → ℕ}
    (D : Higher.InducedCopies ρ σ m) (ins : T →ₗ[R] A) (ret : A →ₗ[R] T)
    (hi : ins ∈ MapLift.hom τ ρ) (hr : ret ∈ MapLift.hom ρ τ)
    (hs : ∀ x, ret (ins x) = x)

include D hi hr hs in
theorem bounded (h : ∀ i, 0 < m i → Local (Norms.act (σ i))) :
    ∃ n : I → ℕ, n ≤ m ∧ Nonempty (Higher.InducedCopies τ σ n) := by
  obtain ⟨J,⟨d⟩⟩ := summand D ins ret hi hr hs (fun j => h j.1 (Nat.zero_lt_of_lt j.2.isLt))
  exact ⟨count J,count_le J,⟨regroup J d⟩⟩

end

open Smith

variable {G I A T : Type} [Group G] [Fintype G] [Fintype I]
    {p : ℕ} [Fact p.Prime] [AddCommGroup A] [Module (Zp p) A]
    [AddCommGroup T] [Module (Zp p) T] {ρ : Representation (Zp p) G A}
    {τ : Representation (Zp p) G T} {P : I → Subgroup G}
    {M L V : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Free ℤ (M i)]
    [∀ i, Module.Finite ℤ (M i)] [∀ i, AddCommGroup (L i)] [∀ i, Module (Zp p) (L i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
    {σ : ∀ i, Representation ℤ (P i) (M i)}
    {σp : ∀ i, Representation (ZMod p) (P i) (V i)}
    {σl : ∀ i, Representation (Zp p) (P i) (L i)}
    {f : ∀ i, M i →ₗ[ℤ] V i}
    (hf : ∀ i, MapLift.Change (σ i) (σp i) (f i))
    (a : ∀ i, M i →ₗ[ℤ] L i) [∀ i, IsLocalizedModule (primeIdeal p).primeCompl (a i)]
    (ha : ∀ i t x, a i (σ i t x) = σl i t (a i x))
    (ins : T →ₗ[Zp p] A) (ret : A →ₗ[Zp p] T)
    (hi : ins ∈ MapLift.hom τ ρ) (hr : ret ∈ MapLift.hom ρ τ)
    (hs : ∀ x, ret (ins x) = x)

include hf a ha hi hr hs in
theorem localized_bounded {m : I → ℕ} (D : Higher.InducedCopies ρ σl m)
    (h : ∀ i, 0 < m i →
      Actual.Indecomposable (MonoidAlgebra (ZMod p) G) (Norms.act (σp i)).asModule) :
    ∃ n : I → ℕ, n ≤ m ∧ Nonempty (Higher.InducedCopies τ σl n) :=
  bounded D ins ret hi hr hs fun i hp => induced_local (hf i) (a i) (ha i) (h i hp)

end
end CommutingLifts.LieVertices.LocalSplit
