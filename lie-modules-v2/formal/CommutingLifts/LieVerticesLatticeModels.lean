module
public import CommutingLifts.LieVerticesMatchedTransport

/-!
# Normalizer comparison from order-theoretic rules in the fixed lattices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction

namespace Flags

variable {D G : Type} [Group G] [Lattice D] [BoundedOrder D]

namespace Symmetry
variable [Symmetry G D]

open FlagAction Cancellation

variable [Fintype D] {P : Subgroup G} (K : Type) [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)

abbrev mat (D K : Type) [Lattice D] [BoundedOrder D] [Field K] :=
  coboundary K (⊥ : D) ⊤

omit [Fintype D] in
theorem restriction_grade (Q : Subgroup G) (x : Full (stable Q D)) :
    -rank (fixed Q D x).val = -rank x := congrArg Neg.neg (fixed_grade Q x)

def restricted_matching {Q : Subgroup G} (a : Rule (⊥ : stable Q D) ⊤)
    {n : ℤ} (ha : a.Single n) :
    Morse.Matching (fun i : fixedPoints Q (Full D) => -rank i.val)
      (restriction Q (mat D K)) (-n) :=
  (a.matching K ha).transfer (fixed Q D) (restriction_grade Q)
    (fixed_matrix Q K)

def Admits (D : Type) [Lattice D] [BoundedOrder D] :=
  ∃ (a : Rule (⊥ : D) ⊤) (n : ℤ), a.Single n

variable [Fintype G]

include hp in
theorem comparison (loc : ∀ Q ≤ P, Admits (stable Q D)) :
    Nonempty (Actual.Model K P
      (outer (G := G) (d := mat D K) (matrix (G := G) K) (square K _ _)).asModule
      (inner hp (d := mat D K) (matrix (G := G) K) (square K _ _)).asModule) := by
  apply homology_model hp (matrix (G := G) K) (square K (⊥ : D) ⊤)
    (fun g : P => fun x => congrArg Neg.neg (grades g.val x)) (homogeneous K)
  intro Q hQ
  obtain ⟨a,n,ha⟩ := loc Q hQ
  refine ⟨-n,(restricted_matching K a ha).concentrated ?_ ?_⟩
  · exact fun i j => homogeneous K i.val j.val
  · exact restricted_square (hp.to_le hQ) (matrix (G := G) K) (square K _ _)

end Symmetry
end Flags

end LieVertices

end
end CommutingLifts
