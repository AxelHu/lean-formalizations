module

public import CommutingLifts.LieVerticesMapInduceBaseBlocks

/-!
# Transport of a complete decomposition over any commutative algebra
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
    (D : Higher.Components ρ (fun i => act (σ i)))
    {a : A →ₗ[R] A'} {b : ∀ i, B i →ₗ[R] C i}
    (fa : IsBaseChange S a) (fb : ∀ i, IsBaseChange S (b i))
    (ha : ∀ t x, a (ρ t x) = ρ' t (a x))
    (hb : ∀ i t x, b i (σ i t x) = τ i t (b i x))

/-- Transfer the specified coordinates. No freeness, flatness or characteristic
hypothesis is needed for this step. -/
def baseComponents : Higher.Components ρ' (fun i => act (τ i)) where
  e := baseEquiv fa (base_blocks σ τ b hb fb) D.e
  move t x i := by
    have hd : D.e.toLinearMap ∈ MapLift.hom ρ (blocks σ) := fun g y => funext (D.move g y)
    have he := baseEquiv_move fa (base_blocks σ τ b hb fb) D.e hd ha
      (changeBlocks_move σ τ b hb)
    exact congrFun (he t x) i

theorem baseComponents_apply (x : A) :
    (baseComponents D fa fb ha hb).e (a x) = changeBlocks σ τ b hb (D.e x) :=
  baseEquiv_apply fa (base_blocks σ τ b hb fb) D.e x

theorem baseComponents_value (x : A) (i : I) (t : G) :
    ((baseComponents D fa fb ha hb).e (a x) i).val t = b i ((D.e x i).val t) := by
  rw [baseComponents_apply,changeBlocks_apply]

theorem baseComponents_inverse (x : Space σ) :
    (baseComponents D fa fb ha hb).e.symm (changeBlocks σ τ b hb x) = a (D.e.symm x) := by
  rw [LinearEquiv.symm_apply_eq,baseComponents_apply,D.e.apply_symm_apply]

end
end CommutingLifts.LieVertices.MapInduce
