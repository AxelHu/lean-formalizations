module

public import CommutingLifts.LieVerticesMapInduceField

/-!
# Localizing the sum of induced lattices
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

open Smith
variable {p : ℕ} [Fact p.Prime]

section
variable {G B : Type} [Group G] [Fintype G] [AddCommGroup B]
    [Free ℤ B] {P : Subgroup G}
    (σ : Representation ℤ P B)
variable {C : Type} [AddCommGroup C] [Module (Zp p) C] (τ : Representation (Zp p) P C)
    (b : B →ₗ[ℤ] C) [IsLocalizedModule (primeIdeal p).primeCompl b]
    (h : ∀ t x, b (σ t x) = τ t (b x))

theorem local_one :
    IsLocalizedModule (primeIdeal p).primeCompl (induce σ τ b h) := by
  let := MapLift.local_pi (p := p) (fun _ : G ⧸ P => b)
  apply MapLift.local_transport (LinearMap.piMap fun _ : G ⧸ P => b) _
    (coordinates σ).symm (coordinates τ).symm
  intro x
  apply (coordinates τ).injective
  rw [induce_coordinates,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end

variable {G I : Type} [Group G] [Fintype G] [Fintype I]
    {P : I → Subgroup G} {B : I → Type} [∀ i, AddCommGroup (B i)]
    [∀ i, Free ℤ (B i)] [∀ i, Module.Finite ℤ (B i)]
    (σ : ∀ i, Representation ℤ (P i) (B i))
variable {C : I → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module (Zp p) (C i)]
    (τ : ∀ i, Representation (Zp p) (P i) (C i)) (b : ∀ i, B i →ₗ[ℤ] C i)
    [∀ i, IsLocalizedModule (primeIdeal p).primeCompl (b i)]
    (h : ∀ i t x, b i (σ i t x) = τ i t (b i x))

theorem local_blocks : IsLocalizedModule (primeIdeal p).primeCompl (blockMap σ τ b h) := by
  let : ∀ i, IsLocalizedModule (primeIdeal p).primeCompl
      (induce (σ i) (τ i) (b i) (h i)) :=
    fun i => local_one (σ i) (τ i) (b i) (h i)
  exact MapLift.local_pi (p := p) (fun i => induce (σ i) (τ i) (b i) (h i))

end
end CommutingLifts.LieVertices.MapInduce
