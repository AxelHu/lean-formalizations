module

public import CommutingLifts.LieVerticesMapInduceInduce

/-!
# Assembly commutes with a change of coefficients
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R S G I : Type} [CommRing R] [CommRing S] [Group G] {P : I → Subgroup G}
    {B C : I → Type} [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module S (C i)]
    (σ : ∀ i, Representation R (P i) (B i)) (τ : ∀ i, Representation S (P i) (C i))
    (b : ∀ i, B i →ₗ[ℤ] C i) (hb : ∀ i t x, b i (σ i t x) = τ i t (b i x))

def blockMap : Space σ →ₗ[ℤ] Space τ :=
  LinearMap.piMap fun i => induce (σ i) (τ i) (b i) (hb i)

@[simp] theorem blockMap_apply (x : Space σ) (i : I) (t : G) :
    (blockMap σ τ b hb x i).val t = b i ((x i).val t) := rfl

theorem blockMap_move (t : G) (x : Space σ) :
    blockMap σ τ b hb (blocks σ t x) = blocks τ t (blockMap σ τ b hb x) := rfl

variable {A D : Type} [AddCommGroup A] [Module R A] [AddCommGroup D] [Module S D]
    (ρ : Representation R G A) (υ : Representation S G D)
    (a : A →ₗ[ℤ] D) (ha : ∀ t x, a (ρ t x) = υ t (a x))
variable [Fintype G] [Fintype I]

include ha in
theorem assemble_change (u : ∀ i, B i →ₗ[R] A) (v : ∀ i, C i →ₗ[S] D)
    (h : ∀ i x, v i (b i x) = a (u i x)) (x : Space σ) :
    assemble υ τ v (blockMap σ τ b hb x) = a (assemble ρ σ u x) := by
  rw [assemble_apply,assemble_apply,map_sum]
  exact sum_congr rfl fun i _ =>
    frob_change (σ i) (τ i) (b i) (hb i) ρ υ a ha (u i) (v i) (h i) _

include ha in
/-- Each summand need only lift the one subgroup map occurring in `v`. -/
theorem lift_pieces (v : Space τ →ₗ[S] D) (hv : v ∈ MapLift.hom (blocks τ) υ)
    (h : ∀ i, ∃ u : B i →ₗ[R] A, u ∈ MapLift.hom (σ i) (Norms.sub ρ (P i)) ∧
      ∀ x, piece τ v i (b i x) = a (u x)) :
    ∃ w : Space σ →ₗ[R] A, w ∈ MapLift.hom (blocks σ) ρ ∧
      ∀ x, v (blockMap σ τ b hb x) = a (w x) := by
  choose u hu he using h
  refine ⟨assemble ρ σ u, assemble_move ρ σ u hu, fun x => ?_⟩
  have hc := assemble_change σ τ b hb ρ υ a ha u (piece τ v) he x
  rwa [assemble_recover υ τ v hv] at hc

include ha in
theorem lift_blocks (v : Space τ →ₗ[S] D) (hv : v ∈ MapLift.hom (blocks τ) υ)
    (h : ∀ i (z : C i →ₗ[S] D), z ∈ MapLift.hom (τ i) (Norms.sub υ (P i)) →
      ∃ u : B i →ₗ[R] A, u ∈ MapLift.hom (σ i) (Norms.sub ρ (P i)) ∧
        ∀ x, z (b i x) = a (u x)) :
    ∃ w : Space σ →ₗ[R] A, w ∈ MapLift.hom (blocks σ) ρ ∧
      ∀ x, v (blockMap σ τ b hb x) = a (w x) :=
  lift_pieces σ τ b hb ρ υ a ha v hv (fun i => h i _ (piece_move υ τ v hv i))

end
end CommutingLifts.LieVertices.MapInduce
