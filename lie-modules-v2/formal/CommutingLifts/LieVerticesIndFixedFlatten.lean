module

public import CommutingLifts.LieVerticesIndFixedAction

/-!
# Combining two levels of equivariant coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G A I : Type} [CommRing R] [Group G]
    [AddCommGroup A] [Module R A] {ρ : Representation R G A}
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {σ : ∀ i, Representation R G (M i)} (D : Higher.Components ρ σ)
    {J : I → Type} {N : ∀ i, J i → Type}
    [∀ i j, AddCommGroup (N i j)] [∀ i j, Module R (N i j)]
    {τ : ∀ i j, Representation R G (N i j)}
    (C : ∀ i, Higher.Components (σ i) (τ i))

/-- A dependent sum of labels allows unequal numbers of terms and empty families. -/
def flatten : Higher.Components ρ (fun j : (i : I) × J i => τ j.1 j.2) where
  e := {
    toFun := fun x j => (C j.1).e (D.e x j.1) j.2
    invFun := fun y => D.e.symm fun i => (C i).e.symm (fun j => y ⟨i,j⟩)
    left_inv x := by
      apply D.e.injective
      rw [D.e.apply_symm_apply]
      exact funext fun i => (C i).e.symm_apply_apply (D.e x i)
    right_inv y := by
      funext j
      rcases j with ⟨i,j⟩
      dsimp only
      rw [D.e.apply_symm_apply]
      exact congrFun ((C i).e.apply_symm_apply (fun k => y ⟨i,k⟩)) j
    map_add' x y := by
      funext j
      simp only [map_add,Pi.add_apply]
    map_smul' r x := by
      funext j
      simp only [map_smul,Pi.smul_apply,RingHom.id_apply] }
  move t x j := by
    change (C j.1).e (D.e (ρ t x) j.1) j.2 = _
    rw [D.move,(C j.1).move]
    rfl

theorem flatten_apply (x : A) (i : I) (j : J i) :
    (flatten D C).e x ⟨i,j⟩ = (C i).e (D.e x i) j := rfl

end
end CommutingLifts.LieVertices.IndFixed
