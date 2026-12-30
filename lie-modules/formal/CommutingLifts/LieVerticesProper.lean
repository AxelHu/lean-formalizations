module
public import CommutingLifts.LieVerticesProjective

/-!
# An intrinsic obstruction to the whole Dynkin ideal being a retract
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Dynkin

open Equiv Submodule

variable (K : Type*) [Field K]

/-- A row of the point representation, evaluated after the Dynkin element. -/
def testRow : (ℕ →₀ K) →+ K :=
  (hookTest K).comp (pointRep K 8 (omegaElement K 8)).toAddMonoidHom

theorem row_smul (r : K) (v : ℕ →₀ K) : testRow K (r • v) = r * testRow K v := by
  change hookTest K (pointRep K 8 (omegaElement K 8) _) = _
  rw [map_smul]
  change r * _ - r * _ = r * (_ - _)
  rw [mul_sub]
  rfl

variable [CharP K 2]

theorem row_letter (i : ℕ) (hi : i ∈ Icc 1 8) : testRow K (Finsupp.single i 1) = 1 := by
  change hookTest K (pointRep K 8 (omegaElement K 8) _) = _
  rw [omega_point K (by decide), hook_value]
  apply sub_eq_zero.mp
  rw [← Int.cast_one, ← Int.cast_sub, CharP.intCast_eq_zero_iff K 2]
  rw [mem_Icc] at hi
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem row_invariant (g : Sn 8) (v : ℕ →₀ K) :
    testRow K (pointRep K 8 (monomial K g) v) = testRow K v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | single i r =>
    have hr : Finsupp.single i r = r • Finsupp.single i (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hr, map_smul, row_smul, row_smul, point_monomial, Finsupp.mapDomain_single]
    by_cases hi : i ∈ Icc 1 8
    · rw [Perm.ofSubtype_apply_of_mem _ hi, row_letter K i hi,
        row_letter K _ (g ⟨i,hi⟩).property]
    · rw [Perm.ofSubtype_apply_of_not_mem _ hi]

theorem row_kills (m : ℕ) (v : ℕ →₀ K) :
    testRow K (pointRep K 8 (omegaAux K 8 (m+1)) v) = 0 := by
  induction m generalizing v with
  | zero =>
    rw [omegaAux, omegaAux, one_mul, map_sub, map_one, LinearMap.sub_apply,
      one_apply_eq_self, map_sub, row_invariant, sub_self]
  | succ m ih =>
    rw [omegaAux, map_mul, mul_apply_eq_comp]
    exact ih _

theorem row_kernel (a : GroupRing K 8) {v : ℕ →₀ K} (hv : testRow K v = 0) :
    testRow K (pointRep K 8 a v) = 0 := by
  induction a using MonoidAlgebra.induction_on with
  | of g => exact (row_invariant K g v).trans hv
  | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_zero]
  | smul r x hx => rw [map_smul, LinearMap.smul_apply, row_smul, hx, mul_zero]

/-- No element of the Lie ideal acts as a right unit on its generator. -/
theorem no_right_unit {e : GroupRing K 8} (he : e ∈ lie K 8) :
    omegaElement K 8 * e ≠ omegaElement K 8 := by
  obtain ⟨a, ha⟩ := mem_span_singleton.mp he
  change a * omegaElement K 8 = e at ha
  intro h
  let v : ℕ →₀ K := Finsupp.single 1 1
  have hz : testRow K (pointRep K 8 e v) = 0 := by
    rw [← ha, map_mul, mul_apply_eq_comp]
    exact row_kernel K a (row_kills K 6 v)
  change hookTest K (pointRep K 8 (omegaElement K 8) (pointRep K 8 e v)) = 0 at hz
  rw [← mul_apply_eq_comp, ← map_mul, h] at hz
  exact one_ne_zero ((row_letter K 1 (by decide)).symm.trans hz)

theorem proper_eight :
    ∃ e ∈ lie K 8, IsIdempotentElem e ∧ e ≠ 0 ∧ omegaElement K 8 * e ≠ omegaElement K 8 := by
  let : StablePowers (GroupRing K 8) := group_ring_regular K 8
  obtain ⟨e, he, hi, hn⟩ := idempotent_of_entry (pairRep K 8) (pair_nonzero K (b := 8) (Or.inr rfl))
    (show entry K 8 8 ≠ 0 by rw [tabloid_unit K 8 le_rfl]; exact one_ne_zero)
    (pair_operator K (by decide) le_rfl (Or.inr rfl))
  exact ⟨e, he, hi, hn, no_right_unit K he⟩

end Dynkin

end LieVertices

end
end CommutingLifts
