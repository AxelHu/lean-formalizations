module
public import CommutingLifts.LieVerticesLabelsSeparate

/-!
# Separating trace evaluations for simple symmetric group modules.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module Dynkin
namespace Labels

variable {K : Type} [Field K] {n : ℕ}
local notation "R" => GroupRing K n
variable {D : Type} [AddCommGroup D] [Module K D] [Module (GroupRing K n) D]
    [IsScalarTower K (GroupRing K n) D] [IsSimpleModule (GroupRing K n) D]
    {P : Type} [AddCommGroup P] [Module (GroupRing K n) P]
    {f : P →ₗ[GroupRing K n] D} (c : Head.Cover f) (s : Retract (GroupRing K n) (GroupRing K n) P)

def character (K : Type) [Field K] (n : ℕ)
    (D : Type) [AddCommGroup D] [Module K D] [Module (GroupRing K n) D]
    [IsScalarTower K (GroupRing K n) D] : GroupRing K n →ₗ[K] K :=
  (LinearMap.trace K D).comp (Algebra.lsmul K K D).toLinearMap

variable (p : ℕ) [Fact p.Prime] [CharP K p]

include c p in
theorem unit_trace [FiniteDimensional K D] : character K n D (marker s) = 1 := by
  let v := f (s.r 1)
  let a := Algebra.lsmul K K D (marker s)
  have ha : a v = v :=
    (map_smul f (s.i (s.r 1)) (s.r 1)).symm.trans (congrArg f (left_generator s (s.r 1)))
  have hq : LinearMap.IsProj (Submodule.span K {v}) a := by
    refine ⟨?_,?_⟩
    · intro x
      let g := (LinearMap.toSpanSingleton R D x).comp s.i
      obtain ⟨h,hh⟩ := Head.factor c g
      obtain ⟨t,ht⟩ := SplitSym.simple_split K p n D h
      exact Submodule.mem_span_singleton.mpr ⟨t,((hh (s.r 1)).trans (ht v)).symm⟩
    · intro x hx
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul,ha]
  change LinearMap.trace K D a = _
  rw [hq.trace,finrank_span_singleton (marked_nonzero c s), Nat.cast_one]

include c in
omit [Fact p.Prime] [CharP K p] [Module K D] [IsScalarTower K (GroupRing K n) D] in
theorem other_trace {V : Type} [AddCommGroup V] [Module K V] [Module (GroupRing K n) V]
    [IsScalarTower K (GroupRing K n) V] [IsSimpleModule (GroupRing K n) V]
    (h : ¬ Nonempty (D ≃ₗ[R] V)) : character K n V (marker s) = 0 := by
  have hz : Algebra.lsmul K K V (marker s) = 0 := LinearMap.ext (off_marker c s h)
  change LinearMap.trace K V (Algebra.lsmul K K V (marker s)) = 0
  rw [hz,map_zero]

end Labels

end LieVertices

end
end CommutingLifts
