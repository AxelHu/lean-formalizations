module
public import CommutingLifts.LieVerticesMarksAdd
public import CommutingLifts.LieVerticesBundleAffine

/-!
# Dimension and isomorphism for all indecomposable summands of the induced affine module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Bundle FlagAction MulAction

namespace Marks

variable {G U K : Type} [Group G] [Fintype G] [Field K]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]
    {P : Subgroup G} {p : ℕ} [Fact p.Prime] [CharP K p]
    (grp : IsPGroup p G)
open Flags.Flat Flags.Flat.Shift Flags.Symmetry

/-- An actual isomorphism with induction, commuting with left translation. -/
def Whole (K : Type) [Field K] (P : Subgroup G)
    (U W : Type) [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K P) W]
    [IsScalarTower K (MonoidAlgebra K P) W] : Prop :=
  ∃ e : U ≃ₗ[K] indSpace K P W, ∀ (g : G) x,
    e (MonoidAlgebra.of K G g • x) = Actual.shift g (e x)

omit [Fact p.Prime] [CharP K p] [IsScalarTower K (MonoidAlgebra K G) U] in
theorem Whole.dimension {W : Type} [AddCommGroup W] [Module K W]
    [Module (MonoidAlgebra K P) W] [IsScalarTower K (MonoidAlgebra K P) W]
    [FiniteDimensional K W] (h : Whole K P U W) :
    finrank K U = Nat.card (G ⧸ P) * finrank K W := by
  obtain ⟨e,_⟩ := h
  rw [(e.trans Bundle.evaluate).finrank_eq,Module.finrank_pi_fintype]
  simp only [sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

include grp in
theorem whole (h : Source.Elementary P p)
    (hi : Indecomposable (MonoidAlgebra K G) U) (ht : InInduction K P U (h.affine K)) :
    Whole K P U (h.affine K) ∧
    ∀ V : Subgroup G, Value K V U
      (Nat.card (fixedPoints V (G ⧸ P)) * size p (height p P - height p V)) := by
  let := h.abelian
  let := h.vector
  let := h.action.symmetry (ZMod p)
  let a := h.action.basis (p := p) K
  obtain ⟨r⟩ := induced_retract a ht
  have single := h.action.induced_single K h.regular grp
  let e := LinearEquiv.ofBijective r.i (r.iso_from_indecomposable single.1 hi.1)
  constructor
  · obtain ⟨b,hb⟩ := realize a
    refine ⟨(e.restrictScalars K).trans b,?_⟩
    intro g x
    change b (e (MonoidAlgebra.of K G g • x)) = Actual.shift g (b (e x))
    rw [map_smul,hb]
  · intro V
    obtain ⟨c⟩ := (induced a).comparison (grp.to_subgroup V)
      (fun Q _ => ⟨_,h.action.all_degrees K h.regular grp Q⟩)
    let ρ := inner (grp.to_subgroup V) (induced a).hd (induced a).square
    let : FiniteDimensional K ρ.asModule :=
      Module.Finite.of_injective ρ.asModuleEquiv.toLinearMap ρ.asModuleEquiv.injective
    refine Value.change ?_ e.symm
    exact value c.iso (ρ.asModuleEquiv.finrank_eq.trans
      (h.action.induced_dimension K h.regular grp V))

end Marks

end LieVertices

end
end CommutingLifts
