module
public import CommutingLifts.LieVerticesFlatTranslation

/-!
# Invariant flats are precisely the pullbacks from the quotient by the translation directions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module AffineSubspace
namespace Flags.Flat.Shift
open scoped Symmetry
variable {V G : Type} [AddCommGroup V] [Group G]
  (s : Shift G V) (R : Type) [Field R] [Module R V] (P : Subgroup G)

def span : Submodule R V := Submodule.span R (Set.range fun g : P => s.move g.val)

theorem part (g : P) : s.move g.val ∈ s.span R P :=
  Submodule.subset_span ⟨g,rfl⟩

abbrev fixed :=
  letI := s.symmetry R
  ↥(Symmetry.stable P (AffineSubspace R V))

theorem directions (A : s.fixed R P) {x : V} (hx : x ∈ A.val) :
    s.span R P ≤ A.val.direction := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  apply (vadd_mem_iff_mem_direction _ hx).mp
  have hh := A.property g
  change translate R (s.move g.val) A.val = A.val at hh
  change s.move g.val + x ∈ A.val
  rw [← hh,mem_translate,add_sub_cancel_left]
  exact hx

def pull (B : AffineSubspace R (V ⧸ s.span R P)) : s.fixed R P := by
  let A := B.comap (s.span R P).mkQ.toAffineMap
  refine ⟨A,?_⟩
  intro g
  change translate R (s.move g.val) A = A
  apply AffineSubspace.ext
  intro x
  rw [mem_translate]
  change (s.span R P).mkQ (x - s.move g.val) ∈ B ↔ (s.span R P).mkQ x ∈ B
  have hk : (s.span R P).mkQ (s.move g.val) = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact s.part R P g
  rw [map_sub,hk,sub_zero]

theorem pull_mem (B : AffineSubspace R (V ⧸ s.span R P)) (x : V) :
    x ∈ (s.pull R P B).val ↔ (s.span R P).mkQ x ∈ B := Iff.rfl

theorem exhaustive (A : s.fixed R P) : ∃ B, s.pull R P B = A := by
  let f := (s.span R P).mkQ
  refine ⟨A.val.map f.toAffineMap,Subtype.ext (AffineSubspace.ext ?_)⟩
  intro x
  rw [pull_mem,AffineSubspace.mem_map]
  constructor
  · rintro ⟨y,hy,h⟩
    change f y = f x at h
    have hxy : x-y ∈ (s.span R P).mkQ.ker := by
      rw [LinearMap.mem_ker,map_sub]
      exact sub_eq_zero.mpr h.symm
    rw [Submodule.ker_mkQ] at hxy
    exact (vsub_right_mem_direction_iff_mem hy x).mp (s.directions R P A hy hxy)
  · exact fun h => ⟨x,h,rfl⟩

def quotient : AffineSubspace R (V ⧸ s.span R P) ≃o s.fixed R P := by
  let e : AffineSubspace R (V ⧸ s.span R P) ↪o s.fixed R P := {
    toFun := s.pull R P
    inj' := by
      intro A B h
      apply AffineSubspace.ext
      intro y
      obtain ⟨x,rfl⟩ := (s.span R P).mkQ_surjective y
      rw [← s.pull_mem,← s.pull_mem,h]
    map_rel_iff' := by
      intro A B
      change s.pull R P A ≤ s.pull R P B ↔ A ≤ B
      constructor
      · intro h y hy
        obtain ⟨x,rfl⟩ := (s.span R P).mkQ_surjective y
        exact (show (s.pull R P A).val ≤ (s.pull R P B).val from h) (x := x) hy
      · exact fun h => (show (s.pull R P A).val ≤ (s.pull R P B).val from AffineSubspace.comap_mono h) }
  exact OrderIso.ofSurjective e (s.exhaustive R P)

end Flags.Flat.Shift

end LieVertices

end
end CommutingLifts
