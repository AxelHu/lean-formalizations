module
public import CommutingLifts.LieVerticesFibreLabels

/-!
# Each primitive decomposition descends with its indexing set and labels
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Fibre
namespace Section

open MonoidAlgebra Module Submodule

variable {K G H : Type} [Field K] [Group G] [Group H] (s : Section G H)

local notation "A" => MonoidAlgebra K G
local notation "R" => MonoidAlgebra K H

local notation "I" => Submodule.span (MonoidAlgebra K H)
local notation "J" => Submodule.span (MonoidAlgebra K G)

variable (w : MonoidAlgebra K H)

open Actual

variable {ι : Type} [Fintype ι] [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p]
    (h : s.Elementary p) (d : Parts K G (Submodule.span (MonoidAlgebra K G) {s.up K w}) ι)

def onInvariants : invariantRing G (End K ↥(J {s.up K w})) →+*
    invariantRing H (End K ↥(I {w})) :=
  (invariantEquiv K H _).toRingHom.comp
    ((s.reduce w).comp (invariantEquiv K G _).symm.toRingHom)

omit [Fintype G] [Fact p.Prime] [CharP K p] in
theorem lin_prim (i : ι) : Primitive (asLinear (d.p i)) :=
  primitive_map (invariantEquiv K G _).symm (d.prim i)

def project (h : s.Elementary p) (d : Parts K G (J {s.up K w}) ι) :
    Parts K H (I {w}) ι where
  p i := s.onInvariants w (d.p i)
  prim i := primitive_map (invariantEquiv K H _)
    (s.reduce_primitive w h (s.lin_prim w d i))
  orthogonal i j hij := by rw [← map_mul,d.orthogonal i j hij,map_zero]
  total := by rw [← map_sum,d.total,map_one]

theorem project_same (i j : ι) :
    Nonempty ((s.project w h d).summand i ≃ₗ[R] (s.project w h d).summand j) ↔
      Nonempty (d.summand i ≃ₗ[A] d.summand j) := by
  rw [← ((s.project w h d).summandRet i).same ((s.project w h d).summandRet j),
    ← (d.summandRet i).same (d.summandRet j)]
  exact s.same_iff w h (s.lin_prim w d i) (s.lin_prim w d j)

theorem project_projective [Fintype H] (i : ι) :
    Projective R ((s.project w h d).summand i) ↔ Projective A (d.summand i) :=
  s.projective_iff w h (s.lin_prim w d i)


end Section
end Fibre

end LieVertices

end
end CommutingLifts
