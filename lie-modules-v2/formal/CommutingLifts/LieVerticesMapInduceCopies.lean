module

public import CommutingLifts.LieVerticesMapInduceComponents

/-!
# Passage to indexed multiplicities without extra lifting hypotheses
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

open Smith
variable {G I A Ap : Type} [Group G] [Fintype G] [Fintype I] [AddCommGroup A]
    {P : I → Subgroup G} {B Bp : I → Type} [∀ i, AddCommGroup (B i)]
    {p : ℕ} [Fact p.Prime] [AddCommGroup Ap] [Module (ZMod p) Ap]
    [∀ i, AddCommGroup (Bp i)] [∀ i, Module (ZMod p) (Bp i)]
    {ρ : Representation ℤ G A} {σ : ∀ i, Representation ℤ (P i) (B i)}
    {ρp : Representation (ZMod p) G Ap}
    {σp : ∀ i, Representation (ZMod p) (P i) (Bp i)}
    {f : A →ₗ[ℤ] Ap} {g : ∀ i, B i →ₗ[ℤ] Bp i}
    (hf : MapLift.Change ρ ρp f) (hg : ∀ i, MapLift.Change (σ i) (σp i) (g i))
    {m : I → ℕ} (D : Higher.InducedCopies ρp σp m)
    (liftEach : ∀ i (u : Bp i →ₗ[ZMod p] Ap), u ∈ MapLift.hom (σp i) (Norms.sub ρp (P i)) →
      ∃ v : B i →ₗ[ℤ] A, v ∈ MapLift.hom (σ i) (Norms.sub ρ (P i)) ∧
        ∀ x, u (g i x) = f (v x))

variable [Free ℤ A] [Module.Finite ℤ A] [∀ i, Free ℤ (B i)] [∀ i, Module.Finite ℤ (B i)]
    {Al : Type} [AddCommGroup Al] [Module (Zp p) Al]
    {Bl : I → Type} [∀ i, AddCommGroup (Bl i)] [∀ i, Module (Zp p) (Bl i)]
    {ρl : Representation (Zp p) G Al}
    {σl : ∀ i, Representation (Zp p) (P i) (Bl i)}
    (a : A →ₗ[ℤ] Al) (b : ∀ i, B i →ₗ[ℤ] Bl i)
    [IsLocalizedModule (primeIdeal p).primeCompl a]
    [∀ i, IsLocalizedModule (primeIdeal p).primeCompl (b i)]
    (ha : ∀ t x, a (ρ t x) = ρl t (a x))
    (hb : ∀ i t x, b i (σ i t x) = σl i t (b i x))

include hf hg D liftEach a b ha hb in
theorem copies :
    Nonempty (Higher.InducedCopies ρl σl m) :=
  components (P := fun j : (i : I) × Fin (m i) => P j.1)
    (B := fun j => B j.1) (Bp := fun j => Bp j.1) (Bl := fun j => Bl j.1)
    (σ := fun j => σ j.1) (σp := fun j => σp j.1) (σl := fun j => σl j.1)
    (g := fun j => g j.1) hf (fun j => hg j.1) D (fun j => liftEach j.1)
    a (fun j => b j.1) ha (fun j => hb j.1)

end
end CommutingLifts.LieVertices.MapInduce
