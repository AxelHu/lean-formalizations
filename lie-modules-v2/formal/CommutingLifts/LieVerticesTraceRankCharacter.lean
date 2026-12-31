module

public import CommutingLifts.LieVerticesTraceRankElements

/-!
# The rational character input, with the identity term automatic
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open Counting Smith

/-- Only traces on nonidentity p-elements need external computation.
The representation is the actual image of the rational Dynkin operator. -/
def Away (p n : ℕ) : Prop :=
  ∀ g : Sn n, IsPGroup p (Subgroup.zpowers g) → g ≠ 1 →
    LinearMap.trace ℚ _ (lieRep ℚ n g) =
      if orderOf g = p ∧ (∀ x : Letter n, g x ≠ x) then -(localSize p n 1 : ℚ) else 0

def CharacterFormula (p n : ℕ) : Prop :=
  ∀ g : Sn n, IsPGroup p (Subgroup.zpowers g) →
    LinearMap.trace ℚ _ (lieRep ℚ n g) =
      if g = 1 then ((n-1).factorial : ℚ)
      else if orderOf g = p ∧ (∀ x : Letter n, g x ≠ x) then -(localSize p n 1 : ℚ) else 0

variable {p n : ℕ}

theorem CharacterFormula.away (h : CharacterFormula p n) : Away p n :=
  fun g hg hn => (h g hg).trans (ite_eq_right hn)

theorem Away.character (hn : 1 ≤ n) (h : Away p n) : CharacterFormula p n := by
  intro g hg
  by_cases he : g = 1
  · subst g
    rw [ite_eq_left rfl,trace_one hn]
  rw [ite_eq_right he]
  exact h g hg he

variable [Fact p.Prime] {P : Subgroup (Sn n)}

theorem summand (hn : 1 ≤ n) (h : Away p n) (gp : IsPGroup p P) (g : P) :
    LinearMap.trace ℚ _ (sub (lieRep ℚ n) P g) +
      (if g ∈ freeElements p P (Letter n) then (localSize p n 1 : ℚ) else 0) =
        if g = 1 then ((n-1).factorial : ℚ) else 0 := by
  by_cases he : g = 1
  · subst g
    have hm : (1 : P) ∉ freeElements p P (Letter n) := by
      obtain ⟨a⟩ := letter_nonempty hn
      exact fun hw => (mem_freeElements.mp hw).2 a (one_smul _ _)
    rw [ite_eq_left rfl,ite_eq_right hm,add_zero,map_one]
    exact (congrArg (LinearMap.trace ℚ _) (map_one (lieRep ℚ n))).symm.trans (trace_one hn)
  change LinearMap.trace ℚ _ (lieRep ℚ n g.val) + _ = _
  rw [ite_eq_right he,h g.val (cyclic_p gp g) (fun e => he (Subtype.ext e))]
  by_cases hm : g ∈ freeElements p P (Letter n)
  · rw [ite_eq_left hm,ite_eq_left ((free_iff g he).mp hm),neg_add_cancel]
  rw [ite_eq_right hm,ite_eq_right (mt (free_iff g he).mpr hm),add_zero]

end
end CommutingLifts.LieVertices.TraceRank
