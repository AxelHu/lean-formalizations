module
public import CommutingLifts.LieVerticesGreenReflect

/-!
# Green correspondence and multiplicity one in both directions from a single comparison.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual MulAction
namespace Green

variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A]
    [Fintype G] (P : Subgroup G)

structure Pair (e : invariantRing G A) (f : invariantRing (N P) A)
    (j : invariantRing G A) : Prop where
  primitive_G : Primitive e
  vertex_G : AtVertex P e
  primitive_N : Primitive f
  vertex_N : AtVertex (E P) f
  restricts : ∀ {ι : Type} [Fintype ι] (d : Decomposition (restrict (N P) e) ι),
    ∃ i, Same (d.p i) f ∧ (∀ k, normal P (d.p k) ≠ 0 ↔ k = i) ∧
      (∀ k, AtVertex (E P) (d.p k) ↔ k = i)
  induces : ∀ {ι : Type} [Fintype ι] (d : Decomposition j ι),
    ∃ i, Same (d.p i) e ∧ (∀ k, localize P (d.p k) ≠ 0 ↔ k = i) ∧
      (∀ k, AtVertex P (d.p k) ↔ k = i)

variable [StablePowers A] {e j : invariantRing G A} {f : invariantRing (N P) A}

theorem pair (he : Primitive e) (hv : AtVertex P e) (hf : IsIdempotentElem f)
    (detect : ∀ x, Inside f x → IsIdempotentElem x → normal P x = 0 → x = 0)
    (match_N : Same (localize P e) (normal P f))
    (match_G : localize P j = normal P f) : Pair P e f j := by
  have hp := equivalent (local_primitive he hv) (hf.map _) match_N
  have hfp := detects _ hf hp detect
  have ht := in_norm _ hv.in_norm match_N hp.idem
  have hw := (vertex P hfp).mpr ⟨hp.nonzero,ht⟩
  refine ⟨he,hv,hfp,hw,?_,?_⟩
  · intro ι _ d
    obtain ⟨i,hi,hn,hu⟩ := restrict_single P he hv d
    refine ⟨i,(same P (d.prim i) hfp ((hu i).mpr rfl) hw).mp ?_,hn,hu⟩
    rwa [hi]
  · intro ι _ d
    rw [← match_G] at hp ht match_N
    obtain ⟨i,hi,hn,hu⟩ := induce_single P hp ht d
    refine ⟨i,(local_same_iff (d.prim i) he ((hu i).mpr rfl) hv).mp ?_,hn,hu⟩
    rw [hi]
    obtain ⟨a,b,h,k⟩ := match_N
    exact ⟨b,a,k,h⟩

end Green

end LieVertices

end
end CommutingLifts
