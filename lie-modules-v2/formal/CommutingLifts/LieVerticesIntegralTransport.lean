module
public import CommutingLifts.LieVerticesRelativeBridge

/-!
# Changing the coefficient coordinates in a family of induced representations.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Norms
namespace LieLattice

variable {R G V W : Type} [CommRing R] [Group G] {P : Subgroup G}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {ρ : Representation R P V} {σ : Representation R P W}
    (e : V ≃ₗ[R] W) (he : ∀ g x, e (ρ g x) = σ g (e x))

def convertInd (he : ∀ g x, e (ρ g x) = σ g (e x)) : induced ρ ≃ₗ[R] induced σ where
  toFun a := ⟨fun g => e (a.val g),by
    intro p g
    exact (congrArg e (a.property p g)).trans (he p _)⟩
  invFun a := ⟨fun g => e.symm (a.val g),by
    intro p g
    change e.symm (a.val (p.val * g)) = ρ p (e.symm (a.val g))
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply, a.property]⟩
  left_inv a := Subtype.ext (funext fun _ => e.symm_apply_apply _)
  right_inv a := Subtype.ext (funext fun _ => e.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add e _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul e _ _)

include he in
theorem convert_move (g : G) (x : induced ρ) :
    convertInd e he (act ρ g x) = act σ g (convertInd e he x) := rfl

variable {I A : Type} [AddCommGroup A] [Module R A] {τ : Representation R G A}
    {Q : I → Subgroup G} {B C : I → Type}
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    {μ : ∀ i, Representation R (Q i) (B i)} {ν : ∀ i, Representation R (Q i) (C i)}

def transportInd (D : Higher.Components τ (fun i => act (μ i)))
    (f : ∀ i, B i ≃ₗ[R] C i) (hf : ∀ i g x, f i (μ i g x) = ν i g (f i x)) :
    Higher.Components τ (fun i => act (ν i)) where
  e := D.e.trans (LinearEquiv.piCongrRight fun i => convertInd (f i) (hf i))
  move g x i := by
    change convertInd (f i) (hf i) (D.e (τ g x) i) =
      act (ν i) g (convertInd (f i) (hf i) (D.e x i))
    rw [D.move, convert_move]

end LieLattice

end LieVertices

end
end CommutingLifts
