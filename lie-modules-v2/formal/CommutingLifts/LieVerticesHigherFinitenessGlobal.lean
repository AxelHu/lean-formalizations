module

public import CommutingLifts.LieVerticesHigherLocalBoundary
public import Mathlib.Algebra.Module.ZMod

/-!
# Finite generation and the group-order annihilator
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A : Type} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup A] [Module R A] (ρ : Rep R G A)

theorem order_killed (n : ℕ) (x : GroupH ρ (n+1)) : Fintype.card G • x = 0 := by
  let P := (⊥ : Subgroup G)
  let C := Standard.model R G
  let v := Norms.sub ρ P
  let e := (Shapiro.iso (n+1) v).trans (acyclicIso v (acyclic_trivial v) n)
  have hs := C.onGroup_scale _ (n+1) (Transfer.diagonal_move ρ P) _
    (Transfer.total_move ρ P) _ (Transfer.scaled ρ P) x
  have hz (y : GroupH (Norms.act v) (n+1)) : y = 0 := e.injective (Subsingleton.elim _ _)
  rw [hz (C.onGroup _ (n+1) (Transfer.diagonal_move ρ P) x),map_zero,show P.index = Fintype.card G from
    Subgroup.index_bot.trans Nat.card_eq_fintype_card,Nat.cast_smul_eq_nsmul] at hs
  exact hs.symm

variable [Module.Finite ℤ A]

theorem finite_over_int (n : ℕ) : Module.Finite ℤ (GroupH ρ n) := by
  let W := (Standard.model R G).window ρ n
  let : Module.Finite ℤ W.mid.carrier :=
    inferInstanceAs (Module.Finite ℤ (Standard.ix G (n+1) → A))
  let : Module.Finite ℤ W.cycles :=
    Module.Finite.of_injective W.cycles.subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
  exact Module.Finite.quotient ℤ W.boundaries

theorem finite_positive (n : ℕ) : Finite (GroupH ρ (n+1)) := by
  let := finite_over_int ρ (n+1)
  let mm : Module (ZMod (Fintype.card G)) (GroupH ρ (n+1)) :=
    AddCommGroup.zmodModule (order_killed ρ n)
  have hfin : Module.Finite (ZMod (Fintype.card G)) (GroupH ρ (n+1)) :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (Fintype.card G)) (GroupH ρ (n+1))
  exact @Module.finite_of_finite (ZMod (Fintype.card G)) _ _ _ mm _ hfin

end
end CommutingLifts.LieVertices.Higher
