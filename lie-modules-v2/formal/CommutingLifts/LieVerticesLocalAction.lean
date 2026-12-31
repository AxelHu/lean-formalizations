module
public import CommutingLifts.LieVerticesHomologyLabel

/-!
# Actions on fixed coordinates before and after passage to homology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module Differential Actual

namespace FlagAction

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X] [Field K]

local notation "M" => Matrix X X K


attribute [local instance] action

variable {d : Matrix X X K} {P : Subgroup G} [Fintype G]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
    (hd : ∀ (g : G) i j, d (g • i) (g • j) = d i j) (sq : d*d = 0)

def restriction (P : Subgroup G) (d : M) :
    Matrix (fixedPoints P X) (fixedPoints P X) K := d.submatrix Subtype.val Subtype.val

omit [Fintype G] in
include hp hd sq in
theorem restricted_square : restriction P d * restriction P d = 0 := by
  let f := FixedMatrix.cut hp (permutes (X := X) (K := K) P)
  let x : invariantRing P M := ⟨d,fun a => fixes hd a.val⟩
  have hh : x*x = 0 := Subtype.ext sq
  exact (map_mul f x x).symm.trans ((congrArg f hh).trans (map_zero f))

omit [Fintype X] [DecidableEq X] [Field K] [Fintype G] in
include hd in
theorem local_entries (g : NormGroup P) (i j : fixedPoints P X) :
    restriction P d (localPerm X g i) (localPerm X g j) = restriction P d i j :=
  hd g.val i.val j.val

include hp in
theorem comparison_entries (g : NormGroup P) (x : Brauer P M) (i j : fixedPoints P X) :
    FixedMatrix.comparison hp (permutes P) (normalAct g x)
        (localPerm X g i) (localPerm X g j) =
      FixedMatrix.comparison hp (permutes P) x i j := by
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact entries g.val v.val i.val j.val

variable {A : Type} [AddCommGroup A] [Module K A] [Module (MonoidAlgebra K G) A]
    [IsScalarTower K (MonoidAlgebra K G) A]

omit [Fintype G] in
theorem global_natural (b : Homology (lin d) ≃ₗ[K] A)
    (he : ∀ g : G, ∃ c : K, c ≠ 0 ∧
      read sq b (cyclePerm (toPerm g) (hd g)) = c • act K G A g) :
    Inverses.Natural (fixes hd) (actHom sq b) := by
  intro g x
  exact read_move sq b (toPerm g) (hd g) g (he g) x
    (Inverses.move (fixes hd) g x) (entries g x.val)

end FlagAction

end LieVertices

end
end CommutingLifts
