module
public import CommutingLifts.LieVerticesMarksAffine

/-!
# A single comparison transfers dimensions for every restricted affine system
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction
namespace Box.System

variable {G X K : Type} [Group G] [Field K] [Fintype X] [MulAction G X]
    (a : System G K X) {T : Subgroup G} [DecidableEq X]
    {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype G] {k : ℤ}

open Flags Flags.Symmetry Flags.Flat Flags.Flat.Shift

theorem value_cut (h : a.Slope p k) (gp : IsPGroup p G) (T : Subgroup G)
    (V : Subgroup T) : Marks.Value K V (a.cut T).space
      (finrank K (Differential.Homology (lin (restriction (V.map T.subtype) a.d)))) := by
  let b := a.cut T
  let gv := (gp.to_subgroup T).to_subgroup V
  obtain ⟨c⟩ := b.comparison gv (fun Q _ => ⟨_,Slope.cut a h T Q⟩)
  let ρ := inner gv b.hd b.square
  let : FiniteDimensional K ρ.asModule :=
    Module.Finite.of_injective ρ.asModuleEquiv.toLinearMap ρ.asModuleEquiv.injective
  exact Marks.value c.iso (ρ.asModuleEquiv.finrank_eq.trans (a.cut_space V).symm.finrank_eq)

theorem cut_copies (h : a.Slope p k) (gp : IsPGroup p G)
    (e : Source.Elementary T p) (y : ℕ → ℕ)
    (dim : ∀ (P : Subgroup G),
      finrank K (Differential.Homology (lin (restriction P a.d))) = y (height p P))
    {ι : Type} [Fintype ι] (d : Parts K T (a.cut T).space ι) :
    ∃ Q : ι → Subgroup T, (∀ i, Vertex K (Q i) (d.summand i)) ∧
      (∀ i, ∃ h : Source.Elementary (Q i) p, Marks.Whole K (Q i) (d.summand i) (h.affine K)) ∧
      Counting.Copies p T Q y := by
  obtain ⟨Q,hv,hi,ha⟩ := (a.cut T).affine_sum e (Slope.cut a h T) d
  refine ⟨Q,hv,hi,?_⟩
  intro V _
  obtain ⟨c⟩ := (a.cut T).comparison ((gp.to_subgroup T).to_subgroup V)
    (fun Q _ => ⟨_,Slope.cut a h T Q⟩)
  have he := (a.value_cut h gp T V).identify c.iso
  rw [dim,show height p (V.map T.subtype) = height p V from
    congrArg (Nat.log p) (Nat.card_congr (Marks.flat V).toEquiv).symm] at he
  exact he.symm.trans (Marks.additivity d c.iso _ (fun i => ha i V))

end Box.System

end LieVertices

end
end CommutingLifts
