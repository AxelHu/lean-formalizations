import BZMesh

/-! # Geometry of the tight hulls in face coordinates -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {ι κ : Type} [Fintype κ] {z : ι → κ → ℕ} {c : ℕ}
variable {A B S T : Finset ι} {i : ι}

theorem enclosed (hz : UnitFaces z c) (ha : A.Nonempty)
    (h : spanCost z c (insert i A) = spanCost z c A) :
    ∀ j, z i j ≤ face z A j := by
  have hm := total_lower hz ha
  unfold spanCost at h
  have eq : total z A = total z (insert i A) := by omega
  have hle (j : κ) (_ : j ∈ univ) :
      face z A j ≤ face z (insert i A) j := face_mono (subset_insert _ _) _
  intro j
  rw [(sum_eq_sum_iff_of_le hle).mp eq j (mem_univ _)]
  exact le_sup (f := fun k => z k j) (mem_insert_self i A)

theorem sum_meet_faces (z : ι → κ → ℕ) (A B : Finset ι) :
    (∑ j, min (face z A j) (face z B j)) + total z (A ∪ B) =
    total z A + total z B := by
  unfold total
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [max_face,min_add_max]

theorem separated_faces (hz : UnitFaces z c)
    (hs : Free (spanCost z c) S)
    (a : A ∈ blocks (spanCost z c) S) (b : B ∈ blocks (spanCost z c) S)
    (h : A ≠ B) :
    ∑ j, min (face z A j) (face z B j) < c := by
  have h1 := mem_blocks.mp a
  have h2 := mem_blocks.mp b
  have ht := block_strict (unit_width hz) hs h1 h2 h
  have hj := sum_meet_faces z A B
  have hA := total_lower hz h1.1.2.1
  have hB := total_lower hz h2.1.2.1
  unfold spanCost at ht
  omega

/-- The closed hulls in the affine hyperplane with coordinate sum c are disjoint. -/
theorem separated_hulls (hz : UnitFaces z c)
    (hs : Free (spanCost z c) S)
    (a : A ∈ blocks (spanCost z c) S) (b : B ∈ blocks (spanCost z c) S)
    (p : κ → ℝ) (hp : ∑ j, p j = (c:ℝ))
    (pa : ∀ j, p j ≤ face z A j) (pb : ∀ j, p j ≤ face z B j) : A = B := by
  by_contra h
  apply (not_le_of_gt (separated_faces hz hs a b h))
  have ht : (c:ℝ) ≤ (∑ j, (min (face z A j) (face z B j) : ℕ) : ℕ) := by
    rw [← hp,Nat.cast_sum]
    apply sum_le_sum
    intro j _
    rw [Nat.cast_min]
    exact le_min (pa j) (pb j)
  exact_mod_cast ht

end BoxRank
