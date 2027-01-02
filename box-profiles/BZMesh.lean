import BZPartition

/-! # Integral simplex grids as an intersecting-submodular width -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {ι κ : Type} [Fintype κ] {z : ι → κ → ℕ} {c : ℕ}
variable {A B S T : Finset ι} {i : ι}

/-- Upper faces in the chart with the lower coordinates negated and translated. -/
def face (z : ι → κ → ℕ) (A : Finset ι) (j : κ) : ℕ :=
  A.sup (fun i => z i j)

def total (z : ι → κ → ℕ) (A : Finset ι) : ℕ :=
  ∑ j, face z A j

def spanCost (z : ι → κ → ℕ) (c : ℕ) (A : Finset ι) : ℕ :=
  total z A - c

omit [Fintype κ] in
theorem face_mono (h : A ⊆ B) (j : κ) :
    face z A j ≤ face z B j := sup_mono h

theorem total_mono (h : A ⊆ B) : total z A ≤ total z B :=
  sum_le_sum fun j _ => face_mono h j

omit [Fintype κ] in
theorem max_face (z : ι → κ → ℕ) (A B : Finset ι) (j : κ) :
    face z (A ∪ B) j = max (face z A j) (face z B j) := sup_union

theorem total_submodular (z : ι → κ → ℕ) (A B : Finset ι) :
    total z (A ∪ B) + total z (A ∩ B) ≤ total z A + total z B := by
  unfold total
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [max_face]
  have hl : face z (A ∩ B) j ≤ face z A j := face_mono inter_subset_left j
  have hr : face z (A ∩ B) j ≤ face z B j := face_mono inter_subset_right j
  omega

def UnitFaces (z : ι → κ → ℕ) (c : ℕ) : Prop := ∀ i, (∑ j, z i j) = c+1

theorem total_unit (hz : UnitFaces z c) (i : ι) : total z {i} = c+1 := by
  simpa only [total,face,sup_singleton] using hz i

theorem total_lower (hz : UnitFaces z c) (ha : A.Nonempty) : c+1 ≤ total z A := by
  obtain ⟨a,h⟩ := ha
  rw [←total_unit hz a]
  exact total_mono (singleton_subset_iff.mpr h)

theorem unit_width (hz : UnitFaces z c) : Width (spanCost z c) where
  unit i := by rw [spanCost,total_unit hz]; omega
  mono _ _ h := Nat.sub_le_sub_right (total_mono h) c
  meet K L h := by
    have hi := total_lower hz h
    have hk := total_lower hz (h.mono (inter_subset_left (s₁ := K) (s₂ := L)))
    have hl := total_lower hz (h.mono (inter_subset_right (s₁ := K) (s₂ := L)))
    have hb : total z K ≤ total z (K ∪ L) := total_mono subset_union_left
    have hu := total_submodular z K L
    unfold spanCost
    omega

end BoxRank
