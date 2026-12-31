module
public import CommutingLifts.LieVerticesWordComparison
public import CommutingLifts.LieVerticesComplement

/-!
# The unconditional splitting in degree sixteen, via two roots and reflected words
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open Dynkin

/-- The given product of eight transpositions, with exactly the original
    labelling on the normalizer quotient. -/
def eightPairs : Word.Frame pairs flip 8 where
  pair := ⟨flip_square, fun h => flip_free (label (⟨1,by decide⟩,false)) (by rw [h];rfl),
    fun _ => Iff.rfl⟩
  pos := by decide
  e := label
  flip := flip_label

theorem eight_inclusion : eightPairs.includeBlocks = inclusion := rfl

variable (K : Type) [Field K] [CharP K 2]

/-- Equation (2.3). No partition-complex or identification hypothesis. -/
def sixteen_comparison : FlagComparison K where
  iso := eightPairs.algebra K
  natural := eightPairs.equivariant

theorem sixteen_norm :
    ∃ z : localRing pairs (globalEnd K), InNorm z ∧ IsIdempotentElem z ∧ z ≠ 0 ∧ z ≠ 1 :=
  actual_norm K (sixteen_comparison K)

/-- In every complete primitive decomposition, at least two summands survive. -/
theorem sixteen_not_unique {ι : Type} [Fintype ι]
    (e : ι → invariantRing (Sn 16) (globalEnd K)) (hprim : ∀ i, Primitive (e i))
    (hsum : ∑ i, e i = 1) :
    ∃ i j, i ≠ j ∧ ¬Traced ⊥ (e i) ∧ ¬Traced ⊥ (e j) :=
  sixteen_visible K (sixteen_comparison K) e hprim hsum

/-- The complement of *any* projective direct summand is decomposable.
    In particular this holds for the projective-free part. -/
theorem sixteen_splits {U V : Submodule (GroupRing K 16) (lie K 16)}
    (h : IsCompl U V) (hp : Module.Projective (GroupRing K 16) V) :
    Decomposable (GroupRing K 16) U :=
  sixteen_complement K (sixteen_comparison K) h hp

end Actual

end LieVertices

end
end CommutingLifts
