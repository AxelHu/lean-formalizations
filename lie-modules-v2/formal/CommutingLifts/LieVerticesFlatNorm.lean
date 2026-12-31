module
public import CommutingLifts.LieVerticesPointNorm
public import CommutingLifts.LieVerticesFlatModel

/-!
# Translation norm zero over every coefficient field for nontrivial affine spaces
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module AffineSubspace
namespace Flags.Flat
variable {R V : Type} [Field R] [AddCommGroup V] [Module R V]

variable [FiniteDimensional R V]

theorem is_point {A : AffineSubspace R V} (h : level A = 1) :
    ∃ x, A = ({x} : AffineSubspace R V) := by
  have hn : A ≠ ⊥ := by intro z; rw [z,empty] at h; omega
  obtain ⟨x,hx⟩ := A.nonempty_iff_ne_bot.mpr hn
  have le : ({x} : AffineSubspace R V) ≤ A := fun y hy => by rwa [eq_of_mem_singleton hy]
  refine ⟨x,?_⟩
  by_contra ne
  have lt := increasing (le.lt_of_ne (Ne.symm ne))
  rw [h,point] at lt
  exact lt_irrefl _ lt

namespace Shift
variable {G : Type} [Group G] (s : Shift G V)

omit [FiniteDimensional R V] in
theorem single (x v : V) :
    shift R v ({x} : AffineSubspace R V) = ({v+x} : AffineSubspace R V) := by
  apply AffineSubspace.ext
  intro y
  change y ∈ translate R v {x} ↔ _
  rw [mem_translate,AffineSubspace.mem_singleton_iff,AffineSubspace.mem_singleton_iff]
  rw [sub_eq_iff_eq_add,add_comm]

omit [FiniteDimensional R V] in
theorem unchanged {x v : V} {A : AffineSubspace R V} (h : x ∈ A) (h' : v+x ∈ A) :
    shift R v A = A := by
  have hv := (vadd_mem_iff_mem_direction v h).mp h'
  apply AffineSubspace.ext
  intro y
  change y ∈ translate R v A ↔ _
  rw [mem_translate,sub_eq_neg_add]
  exact vadd_mem_iff_mem_of_mem_direction (A.direction.neg_mem hv)

variable (R : Type) [Field R] [Module R V] [Finite V]

theorem regular [Nontrivial V] (h : Function.Bijective s.move) :
    letI := s.symmetry R
    Ranked.PointAction G (level (R := R) (V := V)) := by
  let := s.symmetry R
  refine ⟨increasing,empty,?_,?_,?_,?_,?_⟩
  · rw [whole]
    exact Nat.lt_add_of_pos_left finrank_pos
  · intro A hA g
    obtain ⟨x,rfl⟩ := is_point hA
    change level (shift R (s.move g) {x}) = _
    rw [single,point]
  · intro A hA a b hab
    obtain ⟨x,rfl⟩ := is_point hA
    change shift R (s.move a) {x} = shift R (s.move b) {x} at hab
    rw [single,single,AffineSubspace.singleton_eq_singleton_iff] at hab
    exact h.1 (add_right_cancel hab)
  · intro A B hA hB
    obtain ⟨x,rfl⟩ := is_point hA
    obtain ⟨y,rfl⟩ := is_point hB
    obtain ⟨g,hg⟩ := h.2 (y-x)
    refine ⟨g,?_⟩
    change shift R (s.move g) {x} = _
    rw [single,hg,sub_add_cancel]
  · intro A B hA le g le'
    obtain ⟨x,rfl⟩ := is_point hA
    change shift R (s.move g) {x} ≤ B at le'
    rw [single] at le'
    exact unchanged (le (AffineSubspace.mem_singleton x))
      (le' (AffineSubspace.mem_singleton _))

theorem null [Nontrivial V] [Fintype G] (h : Function.Bijective s.move)
    (K : Type) [Field K] : (∑ g : G, s.rho R K g) = 0 := by
  let := s.symmetry R
  obtain ⟨a,ha⟩ := matching (R := R) (V := V)
  refine (s.regular R h).norm_zero K a ?_
  simpa only [whole,Nat.cast_add,Nat.cast_one] using ha

end Shift
end Flags.Flat

end LieVertices

end
end CommutingLifts
