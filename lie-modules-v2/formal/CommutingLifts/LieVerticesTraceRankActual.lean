module

public import CommutingLifts.LieVerticesTraceRankRational

/-!
# The rational trace criterion in the Lie module used by the partition flags
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open Actual Counting Smith

variable {p n : ℕ}

/-- The character on the rational Lie ideal in the ambient group algebra
is the character used in the saturation criterion. -/
theorem trace_actual (g : Sn n) :
    LinearMap.trace ℚ (lie ℚ n) (act ℚ (Sn n) (lie ℚ n) g) =
      LinearMap.trace ℚ _ (lieRep ℚ n g) := by
  have he : (lieIso ℚ n).conj (lieRep ℚ n g) = act ℚ (Sn n) (lie ℚ n) g := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (lieIso ℚ n).surjective y
    change lieIso ℚ n (lieRep ℚ n g ((lieIso ℚ n).symm (lieIso ℚ n x))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact lieIso_move ℚ n g x
  rw [← he,LinearMap.trace_conj']

theorem actual_one (hn : 1 ≤ n) :
    LinearMap.trace ℚ (lie ℚ n) (act ℚ (Sn n) (lie ℚ n) 1) = ((n-1).factorial : ℚ) :=
  (trace_actual _).trans (trace_one hn)

variable [Fact p.Prime]

theorem of_actual_away (hn : 1 ≤ n)
    (h : ∀ g : Sn n, IsPGroup p (Subgroup.zpowers g) → g ≠ 1 →
      LinearMap.trace ℚ (lie ℚ n) (act ℚ (Sn n) (lie ℚ n) g) =
        if orderOf g = p ∧ (∀ x : Letter n, g x ≠ x) then -(localSize p n 1 : ℚ) else 0) :
    ReducedAt p n :=
  of_away hn (fun g gp hg => (trace_actual g).symm.trans (h g gp hg))

theorem of_actual (hn : 1 ≤ n)
    (h : ∀ g : Sn n, IsPGroup p (Subgroup.zpowers g) →
      LinearMap.trace ℚ (lie ℚ n) (act ℚ (Sn n) (lie ℚ n) g) =
        if g = 1 then ((n-1).factorial : ℚ)
        else if orderOf g = p ∧ (∀ x : Letter n, g x ≠ x) then -(localSize p n 1 : ℚ) else 0) :
    ReducedAt p n :=
  of_trace hn (fun g gp => (trace_actual g).symm.trans (h g gp))

end
end CommutingLifts.LieVertices.TraceRank
