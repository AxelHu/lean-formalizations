module
public import CommutingLifts.LieVerticesRelativeApex

/-!
# A direct integral concentration theorem by hyperplane cuts and link induction
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

namespace Simplicial

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y b x o : P} {A : Type} [AddCommGroup A] {n : ℕ}


variable [Fintype P]

omit [OrderBot P] [Geometry P] in
theorem empty_move {S T : Set P} : Moves A 0 S S T := by
  intro f hf _
  refine ⟨0,Submodule.zero_mem _,?_⟩
  rw [deletion_zero,sub_zero]
  intro a hn
  have h : a = [] := List.length_eq_zero_iff.mp (hf hn).2
  subst a
  simp [flag]

/-- An elementary proof in the whole lattice above any start.
Isolate uncovered atoms by their upper links. The higher uncovered
vertices retract to the hyperplane and the latter contracts in a cone. -/
theorem fills_below (hb : b ≤ E) (hy : Y ≤ E) (hg : b ⊓ Y = ⊥)
    (hl : dim b + dim Y + n < dim E) :
    Solves A n (region E Y b) := by
  induction n generalizing b with
  | zero =>
    obtain ⟨H,h,hb',hy'⟩ := room hb hy hg (by omega)
    obtain ⟨o⟩ := h.has_point
    exact Solves.of_move (S := cap E Y b o.val) (fun _ hx => hx.1) empty_move (cap_solved h hy' o.property hb' hg)
  | succ n ih =>
    obtain ⟨H,h,hb',hy'⟩ := room hb hy hg (by omega)
    obtain ⟨o⟩ := h.has_point
    have hx (x : P) (hxr : x ∈ region E Y b) (hr : dim x = dim b + 1) :
        Solves A n (region E Y x) :=
      ih hxr.2.1 hxr.2.2 (by omega)
    have hm := (skip_atoms hx H).trans ((retract h hb').trans (to_cap h hy' o.property))
    exact Solves.of_move (S := cap E Y b o.val) (fun _ hx => hx.1) hm (cap_solved h hy' o.property hb' hg)

theorem lower_exact (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (hy : Y ≤ E) (hl : dim Y + n < dim E) :
    cycles R A (Simplex E Y 0 ⊥) n = boundaries R A (Simplex E Y 0 ⊥) n := by
  rw [← region_bot hy]
  refine le_antisymm ?_ ((ordered_flag _).boundaries_le _ _ _)
  rintro f ⟨hf,hd⟩
  have hs : Solves A n (region E Y ⊥) :=
    fills_below bot_le hy (by simp) (by simpa [Geometry.zero] using hl)
  obtain ⟨g,hg,he⟩ := hs hf hd
  exact ⟨g,hg,he⟩

end Simplicial

end
end CommutingLifts.LieVertices.Relative
