module

public import CommutingLifts.LieVerticesNormChangeCriterion

/-!
# The spanning and dimension formulation over fields
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

variable {K A B : Type} [Field K] [AddCommGroup A] [Free ℤ A] [Module.Finite ℤ A]
    [AddCommGroup B] [Module K B] {c : A →ₗ[ℤ] B}

/-- Recover the spanning and dimension formulation used for field coefficients. -/
theorem field_extension (hc : IsBaseChange K c) : Smith.Extension K c where
  spans := by
    intro x _
    exact hc.inductionOn (motive := fun y => y ∈ Submodule.span K (Set.range c)) x
      (fun y => Submodule.subset_span ⟨y,rfl⟩)
      (fun s _ hy => Submodule.smul_mem _ s hy)
      (fun _ _ hy hz => Submodule.add_mem _ hy hz)
  size := by
    let b := Free.chooseBasis ℤ A
    exact (finrank_eq_card_basis b).trans
      (finrank_eq_card_basis ((b.baseChange K).map hc.equiv)).symm

variable {G T : Type} [Group G] [Fintype G] [Group T]
    {ρ : Representation ℤ G A} {τ : Representation K G B}
    (φ : G →* T) (hφ : Function.Surjective φ)
    (hm : MapLift.Change ρ τ c) (h : invariants ρ φ ≤ normSpace ρ φ)

/-- In particular this realizes reduction to the actual norm image over any
field, without selecting an algebra structure on it over the local integers. -/
theorem norm_change :
    MapLift.Change (deflate ρ φ hφ) (normDeflate τ φ hφ) (normMap φ c hm.move h) where
  toExtension := field_extension
    (normMap_base φ c hm.move h (MapInduce.field_base hm.toExtension))
  move := normMap_move φ c hm.move h hφ

include h in
theorem fixed_change (hr : IsRegular (Fintype.card φ.ker : K)) :
    MapLift.Change (deflate ρ φ hφ) (deflate τ φ hφ) (fixedMap φ c hm.move) where
  toExtension := field_extension
    (fixedMap_base φ c hm.move h (MapInduce.field_base hm.toExtension) hr)
  move := fixedMap_move φ c hm.move hφ

end
end CommutingLifts.LieVertices.NormChange
