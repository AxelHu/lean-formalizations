module

public import CommutingLifts.LieVerticesMapInduceLocalization

/-!
# Integral lifting of the inverse of prescribed modular coordinates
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
theorem lift_chosen
    (h : ∀ i, ∃ v : B i →ₗ[ℤ] A, v ∈ MapLift.hom (σ i) (Norms.sub ρ (P i)) ∧
      ∀ x, piece σp D.e.symm.toLinearMap i (g i x) = f (v x)) :
    ∃ w : Space σ →ₗ[ℤ] A, w ∈ MapLift.hom (blocks σ) ρ ∧
      ∀ x, D.e.symm (blockMap σ σp g (fun i => (hg i).move) x) = f (w x) :=
  lift_pieces σ σp g (fun i => (hg i).move) ρ ρp f hf.move D.e.symm.toLinearMap
    (inverse_move _ _ D) h

variable
    (liftEach : ∀ i (u : Bp i →ₗ[ZMod p] Ap), u ∈ MapLift.hom (σp i) (Norms.sub ρp (P i)) →
      ∃ v : B i →ₗ[ℤ] A, v ∈ MapLift.hom (σ i) (Norms.sub ρ (P i)) ∧
        ∀ x, u (g i x) = f (v x))

include hf liftEach in
theorem lift_inverse :
    ∃ w : Space σ →ₗ[ℤ] A, w ∈ MapLift.hom (blocks σ) ρ ∧
      ∀ x, D.e.symm (blockMap σ σp g (fun i => (hg i).move) x) = f (w x) :=
  lift_chosen hf hg D (fun i =>
    liftEach i _ (piece_move ρp σp _ (inverse_move _ _ D) i))

include hf hg liftEach in
theorem lift_coordinates :
    ∃ w : Space σ →ₗ[ℤ] A, w ∈ MapLift.hom (blocks σ) ρ ∧
      ∀ x i t, (D.e (f (w x)) i).val t = g i ((x i).val t) := by
  obtain ⟨w,hw,he⟩ := lift_inverse hf hg D liftEach
  refine ⟨w,hw,fun x i t => ?_⟩
  rw [← he x, D.e.apply_symm_apply]
  rfl

end
end CommutingLifts.LieVertices.MapInduce
