import AllCosts

/-!
Affine column lemma. Ordinary means no active *linear* index here.
Closed ordinary configurations use the nonvanishing hypothesis in Family.
The extra combinatorial input for a column is the suffix property.
-/

noncomputable section
namespace FlagRecovery.Price
open Finset

variable {ι : Type*} [DecidableEq ι] {w : ι → ℝ}

theorem strict_cost {A D : Finset ι} (sub : A ⊆ D)
    (pos : ∀ i ∈ D, 0 < w i) (eq : cost w D ≤ cost w A) : D = A := by
  refine Subset.antisymm ?_ sub
  intro i hi
  by_contra miss
  have sep : (D \ A).Nonempty := ⟨i, mem_sdiff.mpr ⟨hi,miss⟩⟩
  have p : 0 < cost w (D \ A) :=
    sum_pos (fun j hj => pos j (mem_sdiff.mp hj).1) sep
  have t : cost w (D \ A) + cost w A = cost w D := sum_sdiff sub
  linarith only [p, t, eq]

namespace Family
variable (F : Family ι)

/-- The minimizing closed ordinary part accounts for every additional
position in the closure, including all possible ties. -/
theorem union_closed (remove : F.Removable) {D : Finset ι} (ad : F.admissible D) :
    ∃ P, F.closed P ∧ F.ordinary P ∧ F.closed (D ∪ P) ∧
      F.info (D ∪ P) = F.info D ∧ F.info D = F.info P + cost F.w (D \ P) := by
  obtain ⟨J, jc, dj, eq⟩ := F.extend ad
  obtain ⟨Q, qj, qc, qo, delta⟩ := F.descend remove jc
  have aq := F.closed_adm qc
  have du := F.union ad aq
  have uq : D ∪ Q ⊆ J := union_subset dj qj
  have ug : F.info (D ∪ Q) = F.info D :=
    le_antisymm ((F.mono du (F.closed_adm jc) uq).trans_eq eq)
      (F.mono ad du subset_union_left)
  have cap := F.increment aq du subset_union_right
  have part : cost F.w ((D ∪ Q) \ Q) + cost F.w Q = cost F.w (D ∪ Q) :=
    sum_sdiff subset_union_right
  have unionEq := strict_cost uq (w := F.w)
    (fun i hi => F.positive i (F.within (F.closed_adm jc) hi))
    (by linarith only [part, delta, cap, eq, ug])
  have diff : (D ∪ Q) \ Q = D \ Q := by
    ext i
    simp
    tauto
  refine ⟨Q, qc, qo, by rwa [← unionEq], ug, ?_⟩
  rw [diff] at part
  rw [unionEq] at delta
  linarith only [part, delta, ug]

/-- If a visible suffix of the first column meets the prefix, its
union with that prefix contains the whole column. -/
def SuffixAt (D C : Finset ι) : Prop :=
  ∀ P, F.closed P → F.ordinary P → ¬Disjoint D P → C ⊆ D ∪ P

theorem prefix_closed (remove : F.Removable) {D C : Finset ι}
    (ad : F.admissible D) (ac : F.admissible C) (suffix : F.SuffixAt D C)
    (zero : F.info ∅ = 0) (less : F.info D < F.info C) :
    F.closed D ∧ F.info D = cost F.w D := by
  obtain ⟨P, pc, po, uc, same, paid⟩ := F.union_closed remove ad
  have disj : Disjoint D P := by
    by_contra meet
    have cover := suffix P pc po meet
    exact (not_le.mpr less) ((F.mono ac (F.closed_adm uc) cover).trans_eq same)
  rw [sdiff_eq_self_of_disjoint disj] at paid
  have empty : P = ∅ := by
    by_contra h
    have hp := F.nonzero pc po (nonempty_iff_ne_empty.mpr h)
    linarith only [F.cap ad, hp, paid]
  rw [empty, union_empty] at uc
  rw [empty, zero, zero_add] at paid
  exact ⟨uc, paid⟩

theorem prefix_cost (remove : F.Removable) {D C : Finset ι}
    (ad : F.admissible D) (ac : F.admissible C) (sub : D ⊆ C)
    (suffix : F.SuffixAt D C) (zero : F.info ∅ = 0) :
    F.info D = min (F.info C) (cost F.w D) := by
  apply le_antisymm (le_min (F.mono ad ac sub) (F.cap ad))
  by_cases less : F.info D < F.info C
  · exact (min_le_right _ _).trans_eq (F.prefix_closed remove ad ac suffix zero less).2.symm
  exact (min_le_left _ _).trans (le_of_not_gt less)

end Family
end FlagRecovery.Price
