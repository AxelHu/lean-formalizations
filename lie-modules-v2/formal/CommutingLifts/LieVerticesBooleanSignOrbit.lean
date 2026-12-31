module

public import CommutingLifts.LieVerticesBooleanSignRelabel
public import CommutingLifts.LieVerticesFixedTransport
public import CommutingLifts.LieVerticesNormalFlags

/-!
# The Boolean lattice of orbit labels and the fixed-flag matrix
-/

@[expose] public section

namespace CommutingLifts.LieVertices.BooleanSign
noncomputable section

open Finset Module Differential FlagAction MulAction Equiv Flags
open scoped Classical Flags.Symmetry Flags.Boolean

open Symmetry Actual Partition
open Flags.Boolean (translation)

variable {G : Type} [Group G] (X : Type) [MulAction G X] {P : Subgroup G}

/-- Pullback along the quotient to orbit labels intertwines both Boolean actions. -/
theorem subset_square (g : NormGroup P) (A : Set (Index P X)) :
    relabel g.val (embedding (Boolean.quotient (X := X) P) A) =
      embedding (Boolean.quotient (X := X) P) (translation (Normal.slots P X g) A) := by
  ext x
  change Partition.label P (g.val⁻¹ • x) ∈ A ↔
    (Normal.slots P X g)⁻¹ (Partition.label P x) ∈ A
  rw [← map_inv,Normal.on_label]
  rfl

abbrev fixedFlags (P : Subgroup G) (X : Type) [MulAction G X] :=
  lift (Boolean.quotient (X := X) P)

theorem flag_square (g : NormGroup P) (x : Full (Set (Index P X))) :
    weylHom P (Full (Set X)) (toWeyl P g) (fixedFlags P X x) =
      fixedFlags P X (Normal.slots P X g • x) :=
  lifted (Boolean.quotient (X := X) P) g
    (translation (X := Index P X) (Normal.slots P X g)) (subset_square X g) x

variable (K : Type) [Field K] (P : Subgroup G)

abbrev fixedMatrix (P : Subgroup G) (X K : Type) [MulAction G X] [Field K] :=
  restriction P (mat (Set X) K)

theorem fixed_entries (x y : Full (Set (Index P X))) :
    fixedMatrix P X K (fixedFlags P X x) (fixedFlags P X y) =
      mat (Set (Index P X)) K x y :=
  lift_mat (Boolean.quotient (X := X) P) K x y

variable [Fintype X]

/-- For Boolean flags the restricted differential squares to zero even
without a p-subgroup or characteristic condition. -/
theorem fixed_square : fixedMatrix P X K * fixedMatrix P X K = 0 := by
  apply Matrix.ext
  intro i j
  obtain ⟨x,rfl⟩ := (fixedFlags P X).surjective i
  obtain ⟨y,rfl⟩ := (fixedFlags P X).surjective j
  rw [Matrix.mul_apply,← Equiv.sum_comp (fixedFlags P X)]
  simp only [fixed_entries]
  exact congrArg (fun m : Matrix (Full (Set (Index P X))) (Full (Set (Index P X))) K =>
    m x y) (square K ⊥ ⊤)

end
end CommutingLifts.LieVertices.BooleanSign
