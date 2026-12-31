module

public import CommutingLifts.LieVerticesIndFixedAction

/-!
# Multiplying the copy counts in a two-stage decomposition
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G A I : Type} [CommRing R] [Group G]
    [AddCommGroup A] [Module R A] {ρ : Representation R G A}
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {σ : ∀ i, Representation R G (M i)} (m e : I → ℕ)
    (D : Higher.Components ρ
      (fun j : (k : (i : I) × Fin (m i)) × Fin (e k.1) => σ j.1.1))

/-- Fold two consecutive copy indices, allowing either count to vanish. -/
def condense : Higher.Components ρ
    (fun j : (i : I) × Fin (m i * e i) => σ j.1) where
  e := {
    toFun := fun x j => D.e x ⟨⟨j.1,(finProdFinEquiv.symm j.2).1⟩,
      (finProdFinEquiv.symm j.2).2⟩
    invFun := fun y => D.e.symm fun j => y ⟨j.1.1,finProdFinEquiv (j.1.2,j.2)⟩
    left_inv x := by
      apply D.e.injective
      rw [D.e.apply_symm_apply]
      funext j
      rcases j with ⟨⟨i,k⟩,l⟩
      change D.e x ⟨⟨i,(finProdFinEquiv.symm (finProdFinEquiv (k,l))).1⟩,
        (finProdFinEquiv.symm (finProdFinEquiv (k,l))).2⟩ = _
      rw [Equiv.symm_apply_apply]
    right_inv y := by
      funext j
      rcases j with ⟨i,k⟩
      dsimp only
      rw [D.e.apply_symm_apply]
      change y ⟨i,finProdFinEquiv (finProdFinEquiv.symm k)⟩ = _
      rw [Equiv.apply_symm_apply]
    map_add' x y := by
      funext j
      simp only [map_add,Pi.add_apply]
    map_smul' r x := by
      funext j
      simp only [map_smul,Pi.smul_apply,RingHom.id_apply] }
  move t x j := D.move t x ⟨⟨j.1,(finProdFinEquiv.symm j.2).1⟩,
    (finProdFinEquiv.symm j.2).2⟩

theorem condense_apply (x : A) (i : I) (k : Fin (m i)) (l : Fin (e i)) :
    (condense m e D).e x ⟨i,finProdFinEquiv (k,l)⟩ = D.e x ⟨⟨i,k⟩,l⟩ := by
  change D.e x ⟨⟨i,(finProdFinEquiv.symm (finProdFinEquiv (k,l))).1⟩,
    (finProdFinEquiv.symm (finProdFinEquiv (k,l))).2⟩ = _
  rw [Equiv.symm_apply_apply]

end
end CommutingLifts.LieVertices.IndFixed
