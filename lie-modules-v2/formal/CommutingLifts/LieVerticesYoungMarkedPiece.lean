module

public import CommutingLifts.LieVerticesYoungOrbits
public import CommutingLifts.LieVerticesYoungAlphabet

/-!
# Exactly the Young-invariant multilinear primitives arise by polarization
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Dynkin Finset Module Submodule
open scoped Classical TensorProduct

variable {D K : Type} [Field K] {n : ℕ} {f : Letter n → D}

def chooseMarking (f : Letter n → D) (v : List D) : List (Letter n) :=
  if h : v.Perm ((standard n).map f) then Classical.choose (lift_perm f h) else []

theorem chooseMarking_spec {v : List D} (hv : v.Perm ((standard n).map f)) :
    v = (chooseMarking f v).map f ∧ (chooseMarking f v).Perm (standard n) := by
  rw [chooseMarking,dite_eq_left hv]
  exact Classical.choose_spec (lift_perm f hv)

theorem unmark {z : W K (Letter n)} (hz : z ∈ rearrangements K (standard n))
    (h : ∀ g ∈ subgroup f, Word.subst g z = z) :
    ∃ t ∈ rearrangements K ((standard n).map f), polarize f (standard n) t = z := by
  let c := fun v => atWord (chooseMarking f v) z
  refine ⟨_,fromCoeffs_mem ((standard n).map f) c,?_⟩
  apply ext_degree (polarize_mem _ _ _) hz
  intro u hu
  rw [polarize_at f hu,fromCoeffs_at (hu.map f)]
  obtain ⟨he,hp⟩ := chooseMarking_spec (hu.map f)
  exact fixed_coeffs h hp hu he.symm

abbrev multilin (K : Type) [Field K] (n : ℕ) :=
  piece K singleWeight (standard n : Multiset (Letter n))

theorem mem_multilin (z : W K (Letter n)) : z ∈ multilin K n ↔
    z ∈ rearrangements K (standard n) ∧ z ∈ primitives K (Letter n) := by
  rw [multilin,piece,single_grade]
  rfl

theorem colored_grade {u : W K D} (h : u ∈ piece K singleWeight (content f)) :
    u ∈ rearrangements K ((standard n).map f) := by
  rw [← single_grade]
  exact h.1

def markPiece (K : Type) [Field K] (f : Letter n → D) :
    piece K singleWeight (content f) →ₗ[K] W K (Letter n) :=
  (polarize f (standard n)).comp (piece K singleWeight (content f)).subtype

theorem markPiece_injective (K : Type) [Field K] (f : Letter n → D) :
    Function.Injective (markPiece K f) :=
  fun u v h => Subtype.ext <| polarize_inj f (colored_grade u.property)
    (colored_grade v.property) h

theorem markPiece_range (f : Letter n → D) (z : W K (Letter n)) :
    z ∈ LinearMap.range (markPiece K f) ↔
      z ∈ multilin K n ∧ ∀ g ∈ subgroup f, Word.subst g z = z := by
  rw [mem_multilin]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨⟨polarize_mem _ _ _,(polarize_prim f (colored_grade u.property)).mpr u.property.2⟩,
      fun _ hg => polarize_fixed hg _⟩
  rintro ⟨⟨hz,hp⟩,h⟩
  obtain ⟨t,ht,rfl⟩ := unmark hz h
  have h' : t ∈ homogeneous K singleWeight (content f) := by
    rwa [content,single_grade]
  exact ⟨⟨t,h',(polarize_prim f ht).mp hp⟩,rfl⟩

end
end CommutingLifts.LieVertices.Young
