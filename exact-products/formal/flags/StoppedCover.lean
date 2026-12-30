import CappedPaths

/-!
# First failure instead of a maximal inequality

Each candidate charges a set of samples at its start. If a later
window meets an earlier one, its entire start is inside the earlier
window. This follows from conditioning on the entered child.
A comparison of sums on each window suffices, even if the pointwise
comparison on that window fails. Repeated starts are counted once.
-/

noncomputable section
namespace FlagRecovery.Cap
open Finset

variable {A S : Type*} [DecidableEq S] (clock : A → ℕ)
    (entry window : A → Finset S)
    (inhabited : ∀ a, (window a).Nonempty)
    (adapted : ∀ a b, clock a ≤ clock b →
      ¬Disjoint (window a) (window b) → entry b ⊆ window a)
    (fee source : S → ℝ)
    (fp : ∀ z, 0 ≤ fee z) (sp : ∀ z, 0 ≤ source z)

include inhabited adapted fp sp in
theorem stopped (s : Finset A)
    (pays : ∀ a ∈ s, ∑ z ∈ window a, fee z ≤ ∑ z ∈ window a, source z) :
    ∑ z ∈ s.biUnion entry, fee z ≤ ∑ z ∈ s.biUnion window, source z := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with nil | full
    · simp [nil]
    obtain ⟨a,ha,least⟩ := exists_min_image s clock full
    let t := s.filter fun b => Disjoint (window a) (window b)
    have proper : t ⊂ s := by
      refine filter_ssubset.mpr ⟨a,ha,?_⟩
      obtain ⟨z,hz⟩ := inhabited a
      exact fun h => disjoint_left.mp h hz hz
    have sep : Disjoint (window a) (t.biUnion window) :=
      (disjoint_biUnion_right _ _ _).mpr fun b hb => (mem_filter.mp hb).2
    have cov : s.biUnion entry ⊆ window a ∪ t.biUnion entry := by
      intro z hz
      obtain ⟨b,hb,zs⟩ := mem_biUnion.mp hz
      by_cases h : Disjoint (window a) (window b)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩,zs⟩)
      · exact mem_union_left _ (adapted a b (least b hb) h zs)
    have sub : window a ∪ t.biUnion window ⊆ s.biUnion window := by
      intro z hz
      rcases mem_union.mp hz with left | right
      · exact mem_biUnion.mpr ⟨a,ha,left⟩
      obtain ⟨b,hb,zb⟩ := mem_biUnion.mp right
      exact mem_biUnion.mpr ⟨b,proper.1 hb,zb⟩
    calc
      _ ≤ ∑ z ∈ window a ∪ t.biUnion entry, fee z :=
        sum_le_sum_of_subset_of_nonneg cov (fun z _ _ => fp z)
      _ ≤ (∑ z ∈ window a, fee z) + ∑ z ∈ t.biUnion entry, fee z := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun z _ => fp z)
      _ ≤ (∑ z ∈ window a, source z) + ∑ z ∈ t.biUnion window, source z :=
        add_le_add (pays a ha) (ih t proper (fun b hb => pays b (proper.1 hb)))
      _ ≤ _ := by
        rw [← sum_union sep]
        exact sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => sp z)

end FlagRecovery.Cap
