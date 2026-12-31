module

public import CommutingLifts.LieVerticesLocalSplitCoordinates

/-!
# Equivariant retracts of a finite sum of local summands
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

variable {R G T I : Type} [CommRing R] [Group G] [AddCommGroup T] [Module R T]
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {τ : Representation R G T} {σ : ∀ i, Representation R G (M i)}
    {E : T →ₗ[R] T} {s : Finset I}
variable {A : Type} [AddCommGroup A] [Module R A] [Fintype I]
    {ρ : Representation R G A} (D : Higher.Components ρ σ)
    (ins : T →ₗ[R] A) (ret : A →ₗ[R] T)
    (hi : ins ∈ MapLift.hom τ ρ) (hr : ret ∈ MapLift.hom ρ τ)
    (hs : ∀ x, ret (ins x) = x)

def of_retract : Expansion τ σ LinearMap.id univ where
  col i := ret.comp (D.e.symm.toLinearMap.comp (MapInduce.incl R M i))
  row i := (D.coord i).comp ins
  col_move i g x := by
    simp only [LinearMap.comp_apply]
    rw [MapInduce.incl_move σ i g,MapInduce.inverse_move ρ σ D g,hr g]
  row_move i g x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hi g x]
    exact D.move g (ins x) i
  col_fix _ _ := rfl
  row_fix _ _ := rfl
  total x := by
    change ∑ i, ret (D.e.symm (MapInduce.incl R M i (D.e (ins x) i))) = x
    rw [← map_sum,← map_sum,MapInduce.sum_incl,D.e.symm_apply_apply,hs]

include D hi hr hs in
theorem summand (h : ∀ i, Local (σ i)) :
    ∃ J : Finset I, Nonempty (Higher.Components τ (fun j : J => σ j.val)) := by
  obtain ⟨J,_,⟨d⟩⟩ := (of_retract D ins ret hi hr hs).diagonalize (fun i _ => h i)
  exact ⟨J,⟨d.components⟩⟩

end
end CommutingLifts.LieVertices.LocalSplit
