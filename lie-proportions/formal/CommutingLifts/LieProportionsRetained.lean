module
public import CommutingLifts.LieProportionsSeparation
public import CommutingLifts.LieProportionsRankLimit

/-!
# The retained term as a lower bound for the actual universal projection
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Generators

open Necklaces Tree Place Split Module Series Radius

variable {K : Type} [Field K] {n p : ℕ}

/-- The free generator input of Lemma 2.1, with the Lazard basis of Section 3.
    The indexing set is constructed in Chains.lean. The PBW field concerns
    ordinary ordered products only. -/
structure Supply (K : Type) [Field K] (p n : ℕ) where
  a : Generating K n
  idem : ∀ i, IsIdempotentElem (a i)
  in_lie : ∀ i, a i ∈ principal (dyn K (i.val+1))
  z : (m : ℕ) → Tags (Slot m p n) → Words K (Fin (m+2))
  spans : ∀ m, Spans a (z m)
  pbw : ∀ m, LinearIndependent K (expression (z m))

theorem Supply.relations (s : Supply K p n) :
    Separates (plainColumn s.a) (lieColumn s.a) :=
  label_relations (s.spans n) (s.pbw n)
    ⟨Fin.castAdd 2, fun _ _ he => Fin.ext (congrArg (@Fin.val (n+2)) he)⟩

theorem Supply.retained (s : Supply K p n) {e : Regular K n}
    (h : Cover (dyn K n) e) (m : ℕ) :
    kept (generator m p) n ≤ (tensorRank (Fin (m+2)) e : ℝ) := by
  rw [← count]
  apply Nat.cast_le.mpr
  rw [Fintype.card_sigma]
  exact (sum_le_sum (fun c _ => rank_column (s.spans m) (s.pbw m) c)).trans
    (constructed_le _ h (fixes s.idem) (belongs s.in_lie) s.relations)

theorem Supply.tensor_bound (s : Supply K p n) {e : Regular K n}
    (h : Cover (dyn K n) e) (hp : 2 ≤ p) (hn : n ≠ 0) (m : ℕ) :
    1 - n * (tensorRank (Fin (m+2)) e : ℝ) / size m ^ n ≤ 560 * (n * ((100:ℝ)/101)^n) := by
  have hb := normalized m p n hp hn
  have hd : (0 : ℝ) < size m := by linarith [two_le m]
  exact (sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (s.retained h m) (Nat.cast_nonneg n))
      (pow_nonneg hd.le n)) 1).trans hb

theorem Supply.projective_bound (s : Supply K p n) {e : Regular K n}
    (h : Cover (dyn K n) e) (hp : 2 ≤ p) (hn : n ≠ 0) :
    1 - (finrank K (principal e) : ℝ) / (n-1).factorial ≤ 560 * (n * ((100:ℝ)/101)^n) := by
  rw [← labelled_principal]
  exact labelled_fraction e hp hn (s.retained h)

theorem Supply.lie_bound (s : Supply K p n) {e : Regular K n}
    (h : Cover (dyn K n) e) (hp : 2 ≤ p) (hn : n ≠ 0) (m : ℕ)
    (pos : 0 < finrank K (lie K (Fin (m+2)) n))
    (witt : n * finrank K (lie K (Fin (m+2)) n) ≤ (m+2)^n) :
    1 - (finrank K (space (Fin (m+2)) e) : ℝ) / finrank K (lie K (Fin (m+2)) n) ≤
      560 * (n * ((100:ℝ)/101)^n) := by
  rw [space_rank]
  apply lie_fraction hp hn _ _ (s.retained h m) (Nat.cast_nonneg _)
  · exact_mod_cast pos
  · unfold size
    exact_mod_cast witt

end Generators

end LieProportions

end
end CommutingLifts
