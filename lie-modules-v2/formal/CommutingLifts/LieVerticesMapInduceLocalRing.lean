module

public import CommutingLifts.LieVerticesMapInduceScalarInverse

/-!
# Restriction over arbitrary local coefficient rings at the same prime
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
    (D : Higher.Components ρp (fun i => act (σp i)))
    (liftEach : ∀ i (u : Bp i →ₗ[ZMod p] Ap), u ∈ MapLift.hom (σp i) (Norms.sub ρp (P i)) →
      ∃ v : B i →ₗ[ℤ] A, v ∈ MapLift.hom (σ i) (Norms.sub ρ (P i)) ∧
        ∀ x, u (g i x) = f (v x))

variable [Free ℤ A] [Module.Finite ℤ A] [∀ i, Free ℤ (B i)] [∀ i, Module.Finite ℤ (B i)]
    {S : Type} [CommRing S]
    {Al : Type} [AddCommGroup Al] [Module S Al]
    {Bl : I → Type} [∀ i, AddCommGroup (Bl i)] [∀ i, Module S (Bl i)]
    {ρl : Representation S G Al}
    {σl : ∀ i, Representation S (P i) (Bl i)}
    {a : A →ₗ[ℤ] Al} {b : ∀ i, B i →ₗ[ℤ] Bl i}
    (fa : IsBaseChange S a) (fb : ∀ i, IsBaseChange S (b i))
    (ha : ∀ t x, a (ρ t x) = ρl t (a x))
    (hb : ∀ i t x, b i (σ i t x) = σl i t (b i x))
variable [IsLocalRing S] (hp : ¬ IsUnit (p : S))

include hf liftEach fa fb ha hp in
theorem simultaneous_local :
    ∃ (w : Space σ →ₗ[ℤ] A) (U : Higher.Components ρl (fun i => act (σl i))),
      w ∈ MapLift.hom (blocks σ) ρ ∧
      (∀ x, D.e.symm (blockMap σ σp g (fun i => (hg i).move) x) = f (w x)) ∧
      ∀ x, U.e.symm (changeBlocks σ σl b hb x) = a (w x) := by
  obtain ⟨w,hw,h⟩ := lift_inverse hf hg D liftEach
  obtain ⟨U,hU⟩ := invert_local hf hg D fa fb ha hb hp w hw h
  exact ⟨w,U,hw,h,hU⟩

include hf hg D liftEach fa fb ha hb hp in
theorem components_local :
    Nonempty (Higher.Components ρl (fun i => act (σl i))) := by
  obtain ⟨_,U,_⟩ := simultaneous_local hf hg D liftEach fa fb ha hb hp
  exact ⟨U⟩

end
end CommutingLifts.LieVertices.MapInduce
