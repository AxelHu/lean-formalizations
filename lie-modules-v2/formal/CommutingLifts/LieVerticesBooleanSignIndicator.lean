module

public import CommutingLifts.LieVerticesBooleanSignBoundary

/-!
# A nonzero top flag and a swap acting on its class
-/

@[expose] public section

namespace CommutingLifts.LieVertices.BooleanSign
noncomputable section

open Finset Module Differential FlagAction MulAction Equiv Flags
open scoped Classical Flags.Symmetry Flags.Boolean

abbrev Coh (X K : Type) [Fintype X] [Field K] :=
  Homology (lin (Symmetry.mat (Set X) K))

abbrev outerAction (G X K : Type) [Group G] [Fintype X] [MulAction G X] [Field K] :=
  outer (d := Symmetry.mat (Set X) K) (Symmetry.matrix (G := G) K) (square K _ _)

variable {X : Type} [Fintype X] (K : Type) [Field K]

/-- The class of the top cochain supported on one maximal flag. -/
def indicator (x : Full (Set X)) (hx : x.val.card = (⊤ : Set X).ncard + 1) : Coh X K :=
  Cut.q K (Ranked.unitCycle K Flags.Boolean.strict x hx)

/-- The unique critical flag supplies an actual nonzero indicator. -/
theorem generator (X : Type) [Fintype X] :
    ∃ (x : Full (Set X)) (hx : x.val.card = (⊤ : Set X).ncard + 1), indicator K x hx ≠ 0 := by
  obtain ⟨r,hr,hc⟩ := Flags.Boolean.counted (A := (⊤ : Set X)) _ rfl
  obtain ⟨i,-⟩ := Fintype.card_eq_one_iff.mp hc
  refine ⟨i.val,Ranked.cell_length (r := Set.ncard) r hr i,?_⟩
  intro h
  have e : r.coordinates K hr (indicator K i.val _) = Pi.single i 1 :=
    Ranked.coord Flags.Boolean.strict K r hr i
  rw [h] at e
  have he := (map_zero (r.coordinates K hr)).symm.trans e
  have ho : (0 : K) = 1 := by simpa only [Pi.zero_apply,Pi.single_eq_same] using congrFun he i
  exact zero_ne_one ho

variable {x : Full (Set X)} {a b : X} [DecidableEq X]
    (u : Initial x a b) (hx : x.val.card = (⊤ : Set X).ncard + 1)

include u in
theorem Initial.negates :
    outerAction (Perm X) X K (swap a b) (indicator K x hx) = -indicator K x hx := by
  refine (Ranked.act K Flags.Boolean.strict (swap a b) x hx).trans ?_
  change Cut.q K _ = -Cut.q K (Ranked.unitCycle K Flags.Boolean.strict x hx)
  rw [eq_neg_iff_add_eq_zero,add_comm,← map_add]
  apply (Retraction.kernel_mk _).mpr
  exact ⟨Pi.single u.face (-1),u.boundary hx K⟩

end
end CommutingLifts.LieVertices.BooleanSign
