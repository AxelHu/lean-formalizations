module
public import CommutingLifts.LieVerticesGeneralized
public import CommutingLifts.LieVerticesEquivariantInverse

/-!
# Deriving the equivariant splitting, with naturality only on cycles
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Differential

variable {R A : Type} [Ring R] [Ring A] {d : R}

namespace Inverses

variable {G : Type} [Group G] [MulSemiringAction G R] [MulSemiringAction G A]
    {P : Subgroup G} (r : Inverses d) (E : Homotopy d ≃+* A)
    (hd : ∀ g : G, g • d = d)

def move (hd : ∀ g : G, g • d = d) (g : G) (x : cycles d) :
    cycles d := ⟨g • x.val,by
  change d * (g • x.val) = (g • x.val) * d
  exact (by simpa only [smul_mul',hd] using congrArg (g • ·) (cycle x))⟩

def Natural (hd : ∀ g : G, g • d = d) (E : Homotopy d ≃+* A) :=
  ∀ (g : G) (x : cycles d), name E (move hd g x) = g • name E x

variable (hn : Natural hd E) (hu : Cancellation.Commutes P r.upper)
    (hl : Cancellation.Commutes P r.lower)

include hl in
theorem clean_move (g : P) (x : R) :
    r.clean (g • x) = move hd g.val (r.clean x) := by
  have hh : g • d = d := hd g.val
  have hm : comm d (g • x) = g • comm d x := by
    rw [comm_eq,comm_eq,smul_sub,smul_mul',smul_mul',hh]
  apply Subtype.ext
  change g • x - r.lower (comm d (g • x)) = g • (x - r.lower (comm d x))
  rw [hm,hl,smul_sub]

include hu hd in
theorem correct_move (g : P) (x : R) : r.correct (g • x) = g • r.correct x := by
  have hh : g • d = d := hd g.val
  rw [correct_eq,correct_eq,hu,smul_sub,border_eq,border_eq,smul_add,smul_mul',smul_mul',hh]

include hu hl hn in
theorem equivar : (r.splitting E).Equivariant P := by
  refine ⟨hd,?_,?_,?_,hl,?_⟩
  · intro g x
    change name E (r.clean (g • x)) = g • name E (r.clean x)
    rw [r.clean_move hd hl]
    exact hn g.val _
  · intro g a
    obtain ⟨x,rfl⟩ := name_onto E a
    change r.sectionOf E (g.val • name E x) = g • r.sectionOf E (name E x)
    rw [← hn,r.section_name,r.section_name]
    exact r.correct_move hd hu g x.val
  · intro g x
    change r.upper (r.clean (g • x)).val = g • r.upper (r.clean x).val
    rw [r.clean_move hd hl]
    exact hu g _
  · intro g x hx
    let a : cycles d := ⟨x,hx⟩
    exact (r.proj_on E (move hd g.val a)).trans
      ((hn g.val a).trans (congrArg (g.val • ·) (r.proj_on E a).symm))

end Inverses
end Differential

end LieVertices

end
end CommutingLifts
