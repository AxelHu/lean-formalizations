module

public import CommutingLifts.LieVerticesHigherCharacterTensor

/-!
# Twisting the original permutation-tensor sequence by a genuine character line
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Line

variable {R G B I A L : Type} [CommRing R] [Group G] [CommGroup B] [Fintype B] [Fintype I]
    [AddCommGroup A] [Module R A] [AddCommGroup L] [Module R L]
    {u : Option I → G →* B} {ρ : Rep R G A} {κ : Rep R (G × B) L}

def Sequence.replace (e : Sequence u ρ κ)
    {A' L' : Type} [AddCommGroup A'] [Module R A'] [AddCommGroup L'] [Module R L']
    {ρ' : Rep R G A'} {κ' : Rep R (G × B) L'}
    (f : A ≃ₗ[R] A') (hf : Equivariant ρ ρ' f.toLinearMap)
    (l : L' ≃ₗ[R] L) (hl : Equivariant κ' κ l.toLinearMap) :
    Sequence u ρ' κ' := by
  let F : Families I B A ≃ₗ[R] Families I B A' :=
    LinearEquiv.piCongrRight fun _ => LinearEquiv.piCongrRight fun _ => f
  refine {
    i := F.toLinearMap.comp (e.i.comp l.toLinearMap)
    injective := F.injective.comp (e.injective.comp l.injective)
    equivariant := ?_
    exact := ?_ }
  · intro g x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hl,e.equivariant]
    funext j t
    exact hf g.1 _
  intro y
  obtain ⟨z,rfl⟩ := F.surjective y
  have hz : aug R I B A' (F z) = f (aug R I B A z) := by
    change ∑ j, ∑ t, f (z j t) = f (∑ j, ∑ t, z j t)
    simp only [map_sum]
  rw [hz,map_eq_zero_iff f f.injective,e.exact]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨v,rfl⟩ := l.surjective x
    exact ⟨v,rfl⟩
  rintro ⟨v,hv⟩
  exact ⟨l v,F.injective hv⟩

def TensorSequence.twist (e : TensorSequence u ρ κ) (χ : G →* Rˣ) :
    Sequence u (ρ.tprod (Character.line χ))
      (κ.tprod (Character.line (χ.comp (MonoidHom.fst G B)))) :=
  (e.sequence.twist χ).replace (Character.tensorRelabel ρ χ).e
    (Character.tensorRelabel ρ χ).move (TensorProduct.rid R L)
    (Character.tensor_move κ _)

end Line

end
end CommutingLifts.LieVertices.Higher
