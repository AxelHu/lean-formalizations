module
public import CommutingLifts.LieVerticesCountingProbability

/-!
# Transitivity of the normalizer on subspaces of a fixed dimension
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin Actual Module

variable {p : ℕ} [hp : Fact p.Prime]

theorem extend_equal {D : Type} [Group D] [Finite D] (hD : Source.Elementary D p)
    {U V : Subgroup D} (hc : Nat.card U = Nat.card V) :
    ∃ e : MulAut D, ∀ x ∈ U, e x ∈ V := by
  let := hD.abelian
  let := hD.vector
  let S := AddSubgroup.toZModSubmodule p (Subgroup.toAddSubgroup U)
  let T := AddSubgroup.toZModSubmodule p (Subgroup.toAddSubgroup V)
  have hs : finrank (ZMod p) S = finrank (ZMod p) T := by
    rw [← log_dim p (U := S), ← log_dim p (U := T)]
    exact congrArg (Nat.log p) hc
  let e := LinearEquiv.ofFinrankEq S T hs
  obtain ⟨f,hf⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨(MulEquiv.toAdditive (G := D) (H := D)).symm f.toAddEquiv,?_⟩
  intro x hx
  let s : S := ⟨Additive.ofMul x,hx⟩
  change f s.val ∈ T
  rw [← hf s]
  exact (e s).property

variable {n : ℕ} {D V W : Subgroup (Sn n)}

theorem normalizer_transitive (hD : Supported D (Letter n) p)
    (hv : V ≤ D) (hw : W ≤ D) (he : height p V = height p W) :
    ∃ g : Sn n, move g D = D ∧ move g V = W := by
  have hc : Nat.card V = Nat.card W := by
    rw [card_height (supported_down hD hv),card_height (supported_down hD hw),he]
  have hm : Nat.card (V.subgroupOf D) = Nat.card (W.subgroupOf D) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hv).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hw).toEquiv,hc]
  obtain ⟨e,he'⟩ := extend_equal (elementary hD) hm
  let g := Small.FreeAction.affine hD e 1 1
  refine ⟨g,(move_normal _ _).mpr (Small.FreeAction.normalizes hD e 1 1),?_⟩
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨x,hx,rfl⟩
    let z : D := ⟨x,hv hx⟩
    change g * x * g⁻¹ ∈ W
    rw [show g * x * g⁻¹ = (e z).val from Small.FreeAction.affine_conj hD e 1 1 z]
    exact he' z hx
  · rw [(move_conjugate g V).card,hc]

end
end CommutingLifts.LieVertices.Counting
