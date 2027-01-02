import BZEnclosures

/-! # A selection with a covering family and all subfamily budgets -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {ι κ : Type} [Fintype κ] {z : ι → κ → ℕ} {c : ℕ}
variable {A B S T : Finset ι} {i : ι}

theorem select_cells (hz : UnitFaces z c) (T : Finset ι) :
    ∃ S ⊆ T, Free (spanCost z c) S ∧
      ∃ F : Finset (Finset ι),
      (∀ A ∈ F, Tight (spanCost z c) S A) ∧
      (∀ i ∈ T, ∃ A ∈ F, ∀ j, z i j ≤ face z A j) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∑ j, min (face z A j) (face z B j) < c) ∧
      (∑ A ∈ F, spanCost z c A) = S.card ∧
      (∀ G ⊆ F, (∑ A ∈ G, spanCost z c A) ≤ spanCost z c (G.biUnion id)) := by
  have w := unit_width hz
  obtain ⟨S,hst,hs,hmax⟩ := free_exists (spanCost z c) T
  refine ⟨S,hst,hs,blocks (spanCost z c) S,?_,?_,?_,?_,?_⟩
  · exact fun _ h => (mem_blocks.mp h).1
  · intro k hk
    obtain ⟨A,ha,he⟩ := block_cover w hs hmax hk
    exact ⟨A,mem_blocks.mpr ha,enclosed hz ha.1.2.1 he⟩
  · exact fun _ ha _ hb => separated_faces hz hs ha hb
  · exact (block_cost w hs Subset.rfl).trans (congrArg card (block_union w S))
  · exact fun _ h => block_budget w hs h

/-- If some face coordinates are coalesced before selection, the resulting
family also satisfies the budgets in the original geometry. -/
theorem free_of_smaller {r r' : Finset ι → ℕ}
    (hs : Free r S) (h : ∀ A ⊆ S, r A ≤ r' A) : Free r' S :=
  fun A ha => (hs ha).trans (h A ha)

omit [Fintype κ] in
theorem grouped_face_le {β : Type} (f : ι → β → ℕ) (group : κ → Finset β)
    (A : Finset ι) (j : κ) :
    face (fun i k => ∑ b ∈ group k, f i b) A j ≤ ∑ b ∈ group j, face f A b := by
  unfold face
  apply Finset.sup_le_iff.mpr
  intro i hi
  exact sum_le_sum fun b _ => le_sup (f := fun k => f k b) hi

end BoxRank
