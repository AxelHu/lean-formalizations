module

public import CommutingLifts.LieVerticesBooleanSignIndicator

/-!
# All transpositions act by negation on the Boolean line
-/

@[expose] public section

namespace CommutingLifts.LieVertices.BooleanSign
noncomputable section

open Finset Module Differential FlagAction MulAction Equiv Flags
open scoped Classical Flags.Symmetry Flags.Boolean

variable {X : Type} [Fintype X] [DecidableEq X] (K : Type) [Field K]

/-- One nonzero indicator suffices because the entire relative homology is a line. -/
theorem Initial.on_line {x : Full (Set X)} {a b : X} (u : Initial x a b)
    (hx : x.val.card = (⊤ : Set X).ncard + 1) (hv : indicator K x hx ≠ 0) :
    outerAction (Perm X) X K (swap a b) = -1 := by
  apply LinearMap.ext
  intro w
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv).mp (Flags.Boolean.line K) w
  rw [map_smul,u.negates K hx]
  simp

/-- The chosen critical flag need not be adapted to the prescribed
transposition. Conjugate the corresponding swap of its first two points. -/
theorem swap_neg {a b : X} (hne : a ≠ b) :
    outerAction (Perm X) X K (swap a b) = -1 := by
  have h₂ : 2 ≤ (⊤ : Set X).ncard := by
    rw [← Set.ncard_pair hne]
    exact Flags.Boolean.strict.monotone le_top
  obtain ⟨x,hx,hv⟩ := generator K X
  obtain ⟨i,j,u⟩ := exists_initial (x := x) h₂ hx
  obtain ⟨g,hg⟩ := isConj_iff.mp (Perm.isConj_swap u.ne hne)
  rw [← hg,map_mul,map_mul,u.on_line K hx hv]
  apply LinearMap.ext
  intro v
  change outerAction (Perm X) X K g (-(outerAction (Perm X) X K g⁻¹ v)) = -v
  rw [map_neg,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
  rfl

/-- The sign formula includes both the empty and one-point
alphabets, since the induction introduces no swap in those cases. -/
theorem permutation (σ : Perm X) :
    outerAction (Perm X) X K σ = (Perm.sign σ : ℤ) • LinearMap.id := by
  induction σ using Perm.swap_induction_on with
  | one =>
    rw [map_one,map_one,Units.val_one,one_smul]
    rfl
  | swap_mul σ a b ne ih =>
    rw [map_mul,swap_neg K ne,ih,map_mul,Perm.sign_swap ne]
    apply LinearMap.ext
    intro v
    simp

end
end CommutingLifts.LieVertices.BooleanSign
