module

public import CommutingLifts.LieVerticesMapInduceAssembleChange

/-!
# Changing coefficients of all induced summands over a field
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {K : Type} [Field K]

section
variable {G B : Type} [Group G] [Fintype G] [AddCommGroup B]
    [Free ℤ B] [Module.Finite ℤ B] {P : Subgroup G}
    {σ : Representation ℤ P B}
variable {C : Type} [AddCommGroup C] [Module K C]
    {τ : Representation K P C} {b : B →ₗ[ℤ] C}

theorem field_one (h : MapLift.Change σ τ b) :
    MapLift.Change (act σ) (act τ) (induce σ τ b h.move) := by
  refine ⟨?_,induce_move σ τ b h.move⟩
  have hp := MapLift.pi (f := fun _ : G ⧸ P => b) (fun _ => h.toExtension)
  apply MapLift.transport hp (coordinates σ).symm (coordinates τ).symm
  intro x
  apply (coordinates τ).injective
  rw [induce_coordinates,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end

variable {G I : Type} [Group G] [Fintype G] [Fintype I]
    {P : I → Subgroup G} {B : I → Type} [∀ i, AddCommGroup (B i)]
    [∀ i, Free ℤ (B i)] [∀ i, Module.Finite ℤ (B i)]
    {σ : ∀ i, Representation ℤ (P i) (B i)}
variable {C : I → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)]
    {τ : ∀ i, Representation K (P i) (C i)} {b : ∀ i, B i →ₗ[ℤ] C i}

theorem field_blocks (h : ∀ i, MapLift.Change (σ i) (τ i) (b i)) :
    MapLift.Change (blocks σ) (blocks τ) (blockMap σ τ b (fun i => (h i).move)) :=
  ⟨MapLift.pi (f := fun i => induce (σ i) (τ i) (b i) (h i).move)
     (fun i => (field_one (h i)).toExtension),blockMap_move _ _ _ _⟩

end
end CommutingLifts.LieVertices.MapInduce
