module
public import CommutingLifts.LieVerticesTwoCycles
public import CommutingLifts.LieVerticesFixedPairs

/-!
# The canonical Tate comparison for an involution in characteristic two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

namespace Involution

open Differential Module

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    {P : Subgroup G} {z : G}

variable [CharP K 2] (h : TwoTrace.Pair P z)

theorem fixed_iff (x : V) : x ∈ LinearMap.ker (delta K V z) ↔ act K G V z x = x := by
  change x + act K G V z x = 0 ↔ _
  rw [← twice (K := K) x, add_right_inj]

include h in
theorem central (g : NormGroup P) : g.val * z = z * g.val := by
  have hm := (Subgroup.mem_normalizer_iff.mp g.property z).mp ((h.mem z).mpr (Or.inr rfl))
  rcases (h.mem _).mp hm with he|he
  · have eq := mul_inv_eq_iff_eq_mul.mp he
    rw [one_mul] at eq
    exact (h.ne (mul_left_cancel (eq.trans (mul_one g.val).symm))).elim
  · exact mul_inv_eq_iff_eq_mul.mp he

abbrev Tate (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    (z : G) := Homology (delta K V z)

def liftCycles (h : TwoTrace.Pair P z) :
    invariantRing P (End K V) →+* End K (Tate K V z) :=
  (Retraction.exists_retraction (square h)).some.evaluate.comp
    (RingEquiv.subringCongr (eq_cycles h)).toRingHom

theorem liftCycles_onto : Function.Surjective (liftCycles (K := K) (V := V) h) :=
  Retraction.onto_eval _ |>.comp (RingEquiv.subringCongr (eq_cycles h)).surjective

variable [Fintype G]

theorem kernel : properTraces P (End K V) = (liftCycles (K := K) (V := V) h).ker := by
  ext a
  rw [small_iff_null h, (Retraction.exists_retraction (square h)).some.ker_eval]
  rfl

def compare (h : TwoTrace.Pair P z) : Brauer P (End K V) ≃+* End K (Tate K V z) :=
  (Ideal.quotEquivOfEq (kernel h)).trans
    (RingHom.quotientKerEquivOfSurjective (liftCycles_onto h))

omit [CharP K 2] [Fintype G] in
include h in
theorem preserved (f : invariantRing P (End K V)) {x : V}
    (hx : x ∈ LinearMap.ker (delta K V z)) : f.val x ∈ LinearMap.ker (delta K V z) := by
  have a := Retraction.commutes (RingEquiv.subringCongr (eq_cycles h) f) x
  rw [show delta K V z x = 0 from hx, map_zero] at a
  exact a

theorem compare_on (f : invariantRing P (End K V)) (x : LinearMap.ker (delta K V z)) :
    compare h (br P f) ((boundaries _).mkQ x) =
      (boundaries (delta K V z)).mkQ ⟨f.val x, preserved h f x.property⟩ :=
  (Retraction.exists_retraction (square h)).some.on_cycles
    (RingEquiv.subringCongr (eq_cycles h) f) x

omit [Fintype G] in
include h in
theorem translated (g : NormGroup P) (x : LinearMap.ker (delta K V z)) :
    act K G V g.val x.val ∈ LinearMap.ker (delta K V z) := by
  rw [fixed_iff, ← mul_apply_eq_comp, ← map_mul, ← central h g, map_mul, mul_apply_eq_comp,
    (fixed_iff _).mp x.property]

end Involution

end Actual

end LieVertices

end
end CommutingLifts
