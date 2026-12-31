module

public import CommutingLifts.LieVerticesYoungActual

/-!
# Young invariant dimensions in characteristic zero and at a prime
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Dynkin Finset Module Submodule
open scoped Classical TensorProduct

variable {D K : Type} [Field K] {n p : ℕ}

/-- The inverse sends each color word to the sum over all distinct markings.
It is valid even if the order of the Young subgroup vanishes in K. -/
def fixedEquiv (K : Type) [Field K] (hn : 1 ≤ n) (f : Letter n → D) :
    invariants K f ≃ₗ[K] piece K singleWeight (content f) :=
  (LinearEquiv.ofInjective (readFixed K f) (readFixed_inj K f)).trans
    ((LinearEquiv.ofEq _ _ (same_image K hn f)).trans
      (LinearEquiv.ofInjective (markPiece K f) (markPiece_injective K f)).symm)

theorem fixedEquiv_apply (hn : 1 ≤ n) (f : Letter n → D) (u : invariants K f) :
    markPiece K f (fixedEquiv K hn f u) = readFixed K f u := by
  let e := LinearEquiv.ofInjective (markPiece K f) (markPiece_injective K f)
  let v := LinearEquiv.ofEq _ _ (same_image K hn f)
    (LinearEquiv.ofInjective (readFixed K f) (readFixed_inj K f) u)
  exact congrArg Subtype.val (e.apply_symm_apply v)

theorem marked_coefficient (hn : 1 ≤ n) (f : Letter n → D) (u : invariants K f)
    {s : List (Letter n)} (hs : s.Perm (standard n)) :
    atWord s (readFixed K f u) = atWord (s.map f) (fixedEquiv K hn f u).val := by
  rw [← fixedEquiv_apply hn]
  exact polarize_at f hs _

theorem invariant_rank (K : Type) [Field K] (hn : 1 ≤ n) (f : Letter n → D) :
    finrank K (invariants K f) = finrank K (piece K singleWeight (content f)) :=
  (fixedEquiv K hn f).finrank_eq

theorem rational_rank [Finite D] (hn : 1 ≤ n) (f : Letter n → D) :
    finrank ℚ (invariants ℚ f) = witt (content f) := by
  rw [invariant_rank ℚ hn,rational_ordinary (single_positive D)
    (single_bounded D (content f).card) le_rfl,witt]

theorem modular_rank [Finite D] (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hn : 1 ≤ n) (f : Letter n → D) :
    finrank K (invariants K f) = witt (content f) + excess p (content f) := by
  rw [← rational_rank hn f,invariant_rank K hn,invariant_rank ℚ hn,
    ← primitive_excess K p]
  exact (Nat.add_sub_of_le (rank_monotone K p (single_positive D)
    (single_bounded D (content f).card) le_rfl)).symm

/-- The dimension comparison in the Young-subgroup corollary. -/
theorem young_excess [Finite D] (p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) (f : Letter n → D) :
    finrank (ZMod p) (Higher.fixedSub ((Smith.lieRep (ZMod p) n).comp (subgroup f).subtype)) -
      finrank ℚ (Higher.fixedSub ((Smith.lieRep ℚ n).comp (subgroup f).subtype)) =
      excess p (content f) := by
  change finrank (ZMod p) (invariants (ZMod p) f) - finrank ℚ (invariants ℚ f) = _
  rw [invariant_rank _ hn,invariant_rank _ hn,primitive_excess (ZMod p) p]

end
end CommutingLifts.LieVertices.Young
