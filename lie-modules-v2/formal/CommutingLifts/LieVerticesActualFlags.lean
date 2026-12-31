module
public import CommutingLifts.LieVerticesFixedSupport

/-!
# One matching for each fixed partition complex and the resulting comparison
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction

namespace Flags
namespace Partition

variable {G X : Type} [Group G] [MulAction G X]

open scoped Symmetry

variable {P : Subgroup G}

variable [Fintype X] [Finite G] {p : ℕ} [Fact p.Prime] (grp : IsPGroup p P) (a : X)


def degree (p : ℕ) (P : Subgroup G) (a : X) : ℤ :=
  (Fintype.card (Index P X) : ℤ) - 1 + Chart.rank p (stabilizer P a)

include grp in
theorem fixed_rule : ∃ r : Rule (⊥ : Inv P X) ⊤,
    r.Single (degree p P a) ∧
      (∀ x, r.point x = none →
        ∃ y : Sections P X, hits y x ∧ ∀ g, Radical g → g ∈ block a y.val) := by
  obtain ⟨t,h₁,-⟩ := rooted_basis (label P a)
  let A := fun y : Sections P X => Send.rule (lower y) (minimum y) (maximum y) (full y) t
  choose B hB using fun y : Sections P X => (chart a y).exists_rule grp
  have hl : ⊥ ≤ orbitPart P X := bot_le
  refine ⟨Complement.glue hl le_top transverse_anti A B,?_,?_⟩
  · let n : ℤ := (Fintype.card (Index P X) : ℤ) - 1
    apply Complement.concentration hl le_top transverse_anti A B (fun _ => n)
    · intro y
      exact Send.single (lower y) (minimum y) (maximum y) (full y) t h₁
    · intro y
      have he : degree p P a - n = Chart.rank p ((chart a y).sub y.val) := by
        change n + Chart.rank p (stabilizer P a) - n = Chart.rank p (block a y.val)
        rw [stabilizer_block]
        abel
      rw [he]
      exact (hB y).1
  · intro x hx
    obtain ⟨y,hy⟩ := Complement.contains hl le_top transverse_anti A B _ hx
    have he := (Complement.critical hl le_top transverse_anti A B _ hy).mp hx
    exact ⟨y,hy,(hB y).2 _ he.2⟩

include grp a in
theorem admits : Symmetry.Admits (Inv P X) := by
  obtain ⟨r,hr,-⟩ := fixed_rule grp a
  exact ⟨r,_,hr⟩

open FlagAction Symmetry

variable (K : Type) [Field K] [CharP K p]

omit [Finite G] in
include grp a in
theorem comparison [Fintype G] :
    Nonempty (Actual.Model K P
      (outer (G := G) (d := mat (Setoid X) K) (matrix (G := G) K) (square K _ _)).asModule
      (inner grp (d := mat (Setoid X) K) (matrix (G := G) K) (square K _ _)).asModule) :=
  Symmetry.comparison K grp (fun _ h => admits (grp.to_le h) a)

omit [Finite G] in
include grp a in
theorem vanishes [Fintype G] [FaithfulSMul G X] (bad : ¬ Supported P X p) :
    Subsingleton (Homology (lin (restriction P (mat (Setoid X) K)))) := by
  obtain ⟨r,hr,ht⟩ := fixed_rule grp a
  let m := restricted_matching K r hr
  let e := m.coords (fun i j => homogeneous K i.val j.val)
    (restricted_square grp (matrix (G := G) K) (square K _ _))
  have : IsEmpty {i // m.Critical i} := by
    constructor
    rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := (Symmetry.fixed P (Setoid X)).surjective i
    have h := ((r.matching K hr).transfer_critical (Symmetry.fixed P (Setoid X))
      (restriction_grade P) (fixed_matrix P K) j).mp hi
    obtain ⟨y,_,hy⟩ := ht _ (r.none_of_free j h.1 h.2)
    exact bad (supported grp y a hy)
  exact e.injective.subsingleton

end Partition
end Flags

end LieVertices

end
end CommutingLifts
