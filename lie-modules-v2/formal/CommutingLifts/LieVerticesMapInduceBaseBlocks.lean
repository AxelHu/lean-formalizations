module

public import CommutingLifts.LieVerticesMapInduceBaseInduced

/-!
# Extension of scalars for finite families of induced modules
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
    (σ : ∀ i, Representation R (P i) (B i)) (τ : ∀ i, Representation S (P i) (C i))
    (b : ∀ i, B i →ₗ[R] C i) (hb : ∀ i t x, b i (σ i t x) = τ i t (b i x))

def changeBlocks : Space σ →ₗ[R] Space τ :=
  LinearMap.piMap (fun i => changeOne (σ i) (τ i) (b i) (hb i))

@[simp] theorem changeBlocks_apply (x : Space σ) (i : I) (t : G) :
    (changeBlocks σ τ b hb x i).val t = b i ((x i).val t) := rfl

theorem changeBlocks_move (t : G) (x : Space σ) :
    changeBlocks σ τ b hb (blocks σ t x) = blocks τ t (changeBlocks σ τ b hb x) := rfl

theorem base_blocks [Fintype G] [Fintype I] (h : ∀ i, IsBaseChange S (b i)) :
    IsBaseChange S (changeBlocks σ τ b hb) :=
  base_pi (f := fun i => changeOne (σ i) (τ i) (b i) (hb i))
    fun i => base_one (σ i) (τ i) (b i) (hb i) (h i)

end
end CommutingLifts.LieVertices.MapInduce
