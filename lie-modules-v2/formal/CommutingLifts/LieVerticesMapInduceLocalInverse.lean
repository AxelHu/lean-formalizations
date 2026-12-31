module

public import CommutingLifts.LieVerticesMapInduceLift

/-!
# Every lift of the inverse gives an isomorphism of localized lattices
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

include hf in
theorem inverse_regular [Free ℤ A] [Module.Finite ℤ A] [∀ i, Free ℤ (B i)]
    [∀ i, Module.Finite ℤ (B i)] (w : Space σ →ₗ[ℤ] A) (h : ∀ x, D.e.symm (blockMap σ σp g (fun i => (hg i).move) x) = f (w x)) :
    Function.Injective w ∧ ∃ k : ℤ, ¬(p : ℤ) ∣ k ∧ ∀ y : A, k • y ∈ w.range :=
  MapLift.regular (field_blocks hg).toExtension hf.toExtension D.e.symm w h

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

include hf ha in
/-- This construction works for any integral equivariant realization of the inverse.
It does not require a decomposition of the integral lattice over the integers. -/
theorem localize_inverse (w : Space σ →ₗ[ℤ] A) (hw : w ∈ MapLift.hom (blocks σ) ρ)
    (h : ∀ x, D.e.symm (blockMap σ σp g (fun i => (hg i).move) x) = f (w x)) :
    ∃ U : Higher.Components ρl (fun i => act (σl i)), ∀ x, U.e.symm (blockMap σ σl b hb x) = a (w x) := by
  let := local_blocks σ σl b hb
  let e := MapLift.localEquiv (field_blocks hg).toExtension hf.toExtension
    D.e.symm w h (blockMap σ σl b hb) a
  have he : e.toLinearMap ∈ MapLift.hom (blocks σl) ρl :=
    MapLift.localEquiv_hom (field_blocks hg).toExtension hf.toExtension
      D.e.symm w h (blockMap σ σl b hb) a (blockMap_move σ σl b hb) ha hw
  refine ⟨from_inverse _ _ e he,?_⟩
  exact MapLift.localEquiv_apply (field_blocks hg).toExtension hf.toExtension
    D.e.symm w h (blockMap σ σl b hb) a

end
end CommutingLifts.LieVertices.MapInduce
