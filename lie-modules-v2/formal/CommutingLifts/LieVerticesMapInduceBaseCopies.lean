module

public import CommutingLifts.LieVerticesMapInduceCopiesMatch

/-!
# Reusing a decomposition with multiplicities after further scalar extension
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {G I : Type} [Group G] {P : I → Subgroup G}
    {B C : I → Type} [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module S (C i)]
    [∀ i, IsScalarTower R S (C i)]
    [Fintype G] [Fintype I]
    {A A' : Type} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
    [Module S A'] [IsScalarTower R S A']
    {ρ : Representation R G A} {ρ' : Representation S G A'}
    {σ : ∀ i, Representation R (P i) (B i)} {τ : ∀ i, Representation S (P i) (C i)}
    {m : I → ℕ} (D : Higher.InducedCopies ρ σ m)
    {a : A →ₗ[R] A'} {b : ∀ i, B i →ₗ[R] C i}
    (fa : IsBaseChange S a) (fb : ∀ i, IsBaseChange S (b i))
    (ha : ∀ t x, a (ρ t x) = ρ' t (a x))
    (hb : ∀ i t x, b i (σ i t x) = τ i t (b i x))

def baseCopies : Higher.InducedCopies ρ' τ m :=
  baseComponents (P := fun j : (i : I) × Fin (m i) => P j.1)
    (B := fun j => B j.1) (C := fun j => C j.1)
    (σ := fun j => σ j.1) (τ := fun j => τ j.1) (b := fun j => b j.1)
    D fa (fun j => fb j.1) ha (fun j => hb j.1)

theorem baseCopies_value (x : A) (j : (i : I) × Fin (m i)) (t : G) :
    ((baseCopies D fa fb ha hb).e (a x) j).val t = b j.1 ((D.e x j).val t) :=
  baseComponents_value (P := fun j : (i : I) × Fin (m i) => P j.1)
    (B := fun j => B j.1) (C := fun j => C j.1)
    (σ := fun j => σ j.1) (τ := fun j => τ j.1) (b := fun j => b j.1)
    D fa (fun j => fb j.1) ha (fun j => hb j.1) x j t

end
end CommutingLifts.LieVertices.MapInduce
