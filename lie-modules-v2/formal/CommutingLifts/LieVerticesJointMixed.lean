module
public import CommutingLifts.LieVerticesJointSum

/-!
# The mixed comparison with independently chosen labels and degrees on the common nonzero locus
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction Actual ChainPass Matrix MulAction
namespace Joint

variable {G X Y Z K : Type} [Group G] [Field K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

variable {A : Data G K X} {B : Data G K Y} {C : Data G K Z}

open LocalBasis
variable {P : Subgroup G} [MulAction P X] [MulAction P Y]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
    (a : Based P A.ρ) (b : Based P B.ρ)

open Cancellation
variable [Fintype G]
variable {m : Subgroup P → ℤ}
    {c : Model K P A.space (A.below hp a).space}
    {u : Model K P B.space (B.below hp b).space}
    {U : Type} [AddCommGroup U] [Module (MonoidAlgebra K G) U]

abbrev Data.atH (A : Data G K X) (Q : Subgroup P) :=
  Homology (lin (restriction Q A.d))

def Agree (P : Subgroup G) [MulAction P X] [MulAction P Y] (A : Data G K X) (B : Data G K Y)
    (m n : Subgroup P → ℤ) := ∀ Q : Subgroup P, Nontrivial (A.atH Q) →
      Nontrivial (B.atH Q) → m Q = n Q

omit [Fact p.Prime] [CharP K p] [Fintype G] in
theorem anywhere {w : X → ℤ} (d : Matrix X X K)
    (hz : ¬ Nontrivial (Homology (lin d))) (i : ℤ) : Concentrated w d i := by
  let _ := not_nontrivial_iff_subsingleton.mp hz
  constructor
  · intro v hv
    refine ⟨0,map_zero _,fun _ _ => rfl,?_⟩
    rw [sub_zero]
    exact (Retraction.kernel_mk (d := lin d) ⟨v,hv⟩).mp (Subsingleton.elim _ _)
  · intro v hv _
    exact (Retraction.kernel_mk (d := lin d) ⟨v,hv⟩).mp (Subsingleton.elim _ _)

omit [Fact p.Prime] [CharP K p] [Fintype G] in
theorem synchronize {n : Subgroup P → ℤ} (hA : At P A m) (hB : At P B n)
    (both : Agree P A B m n) : ∃ l : Subgroup P → ℤ, At P A l ∧ At P B l := by
  obtain ⟨v,hv,sa,ha⟩ := hA
  obtain ⟨w,hw,sb,hb⟩ := hB
  let l (Q : Subgroup P) := if Nontrivial (A.atH Q) then m Q else n Q
  refine ⟨l,⟨v,hv,sa,?_⟩,w,hw,sb,?_⟩
  · intro Q
    unfold l
    split
    · exact ha Q
    · next h => exact anywhere _ h _
  · intro Q
    unfold l
    split
    · next h =>
      by_cases h' : Nontrivial (B.atH Q)
      · rw [both Q h h']; exact hb Q
      · exact anywhere _ h' _
    · exact hb Q

variable {V : Type} [AddCommGroup V] [Module (MonoidAlgebra K G) V]
    [Module K U] [IsScalarTower K (MonoidAlgebra K G) U]
    [Module K V] [IsScalarTower K (MonoidAlgebra K G) V]

theorem mixed {n : Subgroup P → ℤ} (hA : At P A m) (hB : At P B n)
    (both : Agree P A B m n) (hc : Coherent hp a c) (hu : Coherent hp b u)
    (r : Retract (MonoidAlgebra K G) A.space U)
    (l : Retract (MonoidAlgebra K G) B.space V)
    (hr : Indecomposable (MonoidAlgebra K G) U) (hl : Indecomposable (MonoidAlgebra K G) V)
    (vr : Vertex K P U) (vl : Vertex K P V) :
    Nonempty (c.label r ≃ₗ[MonoidAlgebra K (Weyl P)] u.label l) ↔
      Nonempty (U ≃ₗ[MonoidAlgebra K G] V) := by
  obtain ⟨_,ha,hb⟩ := synchronize hA hB both
  exact common hp a b (based_sum a b) ha hb (at_sum hp a b ha hb)
    hc hu (A.first B) (A.second B) r l hr hl vr vl

end Joint

end LieVertices

end
end CommutingLifts
