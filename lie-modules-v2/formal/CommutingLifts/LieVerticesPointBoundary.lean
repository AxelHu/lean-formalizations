module
public import CommutingLifts.LieVerticesPointOrbits

/-!
# The orbit sum of a top cochain is the coboundary of a single signed orbit of faces
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags.Ranked
open scoped Symmetry
variable {D G : Type} [Lattice D] [BoundedOrder D] [Group G] [Symmetry G D]
  {r : D → ℕ} {x y z : Full D} {i j : D}

namespace PointAction
open Symmetry
variable (t : PointAction G r)

def Face (G : Type) [Group G] [Symmetry G D] (r : D → ℕ) (x y : Full D) : Prop :=
  ∃ (g : G) (i : D), r i = 1 ∧ Inserted i y (g • x)

include t in
theorem happens (hx : x.val.card = r ⊤ + 1) (hy : Face G r x y)
    (hz : Adds y.val z.val) :
    (∃ g : G, g • x = z) ∧ ∃ j : D, r j = 1 ∧ Inserted j y z := by
  obtain ⟨g,i,ri,a⟩ := hy
  have hcard : z.val.card = r ⊤ + 1 := by
    rw [hz.card,← (show Adds y.val (g • x).val from ⟨i,a⟩).card,moved_length g x hx]
  obtain ⟨j,hj,rj⟩ := hit t.strict hcard 1 t.high.le
  have ne := t.missing a ri rj
  have b : Inserted j y z := ⟨ne,hz.named ne hj⟩
  obtain ⟨k,hk⟩ := t.fills a ri b rj
  exact ⟨⟨k*g,by rw [mul_smul,hk]⟩,j,rj,b⟩

variable (K : Type) [Field K]

def faceValue (G : Type) [Group G] [Symmetry G D] (r : D → ℕ) (x y : Full D) : K :=
  if Face G r x y then -1 else 0

include t in
theorem needed (hx : x.val.card = r ⊤ + 1)
    (h : incidence K z.val y.val * faceValue K G r x y ≠ 0) :
    (∃ g : G, g • x = z) ∧ ∃ j : D, r j = 1 ∧ Inserted j y z := by
  rw [faceValue] at h
  split at h
  · exact t.happens hx (by assumption) ((incidence_ne K).mp (left_ne_zero_of_mul h))
  · simp at h

variable [Fintype D]

include t in
theorem face_d (hx : x.val.card = r ⊤ + 1) (z : Full D) :
    Cut.d K ⊥ ⊤ (faceValue K G r x) z = if ∃ g : G, g • x = z then 1 else 0 := by
  rw [Cut.apply_d]
  split
  · rename_i h
    obtain ⟨g,rfl⟩ := h
    obtain ⟨i,y,hi,a⟩ := t.erase (moved_length g x hx)
    have hy : Face G r x y := ⟨g,i,hi,a⟩
    rw [sum_eq_single y]
    · rw [incidence_at K a.1 a.2,bottom_step t.strict t.zero hi,faceValue,ite_eq_left hy]
      simp
    · intro u _ ne
      by_contra h
      obtain ⟨_,j,hj,b⟩ := t.needed K hx h
      have e := level_eq t.strict (x := g • x) b.mem a.mem (hj.trans hi.symm)
      subst j
      exact ne (b.cancel a)
    · simp
  · rename_i h
    apply sum_eq_zero
    intro u _
    by_contra ne
    exact h (t.needed K hx ne).1

include t in
theorem boundary [Fintype G] (hx : x.val.card = r ⊤ + 1) :
    Cut.d K ⊥ ⊤ (faceValue K G r x) =
      ∑ g : G, (Pi.single (g • x) 1 : Full D → K) := by
  funext z
  rw [t.face_d K hx z,Finset.sum_apply]
  split
  · rename_i h
    obtain ⟨g,rfl⟩ := h
    rw [sum_eq_single g]
    · simp
    · intro u _ ne
      exact Pi.single_eq_of_ne (fun h => ne (t.distinct hx h.symm)) _
    · simp
  · rename_i h
    symm
    apply sum_eq_zero
    intro g _
    exact Pi.single_eq_of_ne (fun e => h ⟨g,e.symm⟩) _

end PointAction
end Flags.Ranked

end LieVertices

end
end CommutingLifts
