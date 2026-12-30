module
public import CommutingLifts.LieProportionsPlace
public import Mathlib.RingTheory.Artinian.Ring

/-!
# A single idempotent modulo the radical of a finite ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Split

variable {R : Type} [Ring R]

theorem idempotent_power [Finite R] (x : R) :
    ∃ k : ℕ, 0 < k ∧ IsIdempotentElem (x^k) := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x^i)
  obtain ⟨i, j, hlt, he⟩ : ∃ i j : ℕ, i < j ∧ x^i = x^j :=
    (lt_or_gt_of_ne hne).elim (fun h => ⟨i, j, h, hij⟩) (fun h => ⟨j, i, h, hij.symm⟩)
  let d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hi : x^i * x^d = x^i := by
    rw [← pow_add, Nat.add_sub_of_le hlt.le, he]
  have step (m : ℕ) : x^i * (x^d)^m = x^i := by
    induction m with
    | zero => rw [pow_zero, mul_one]
    | succ m h => rw [pow_succ, ← mul_assoc, h, hi]
  let k := d * (i+1)
  have hk : i ≤ k := Nat.le_succ i |>.trans (Nat.le_mul_of_pos_left _ hd)
  have h : x^i * x^k = x^i := by rw [show k = d*(i+1) from rfl, pow_mul, step]
  refine ⟨k, Nat.mul_pos hd (Nat.succ_pos _), ?_⟩
  change x^k * x^k = x^k
  calc
    _ = x^(k-i) * (x^i * x^k) := by rw [← mul_assoc, ← pow_add x (k-i) i, Nat.sub_add_cancel hk]
    _ = x^k := by rw [h, ← pow_add, Nat.sub_add_cancel hk]

theorem radical_of_left_nil {x : R} (h : ∀ y : R, IsNilpotent (y*x)) :
    x ∈ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  obtain ⟨z, hz⟩ := (h y).isUnit_one_add.exists_left_inv
  rw [mul_add, mul_one] at hz
  exact ⟨z, by rw [Ideal.mem_bot, sub_eq_zero, mul_assoc, add_comm, hz]⟩

/-- The defect of right multiplication by e on the generator lies in the radical. -/
structure Cover (a e : R) : Prop where
  mem : e ∈ Submodule.span R {a}
  idem : IsIdempotentElem e
  defect : a - a*e ∈ Ring.jacobson R

theorem choose_cover [Finite R] (a : R) : ∃ e : R, Cover a e := by
  let I : Ideal R := Submodule.span R {a}
  let s := {e : R | e ∈ I ∧ IsIdempotentElem e}
  let fixed (e : R) := {x : R | x*e = x}
  obtain ⟨e, he, hmax⟩ := Set.Finite.exists_maximalFor fixed s (Set.toFinite _)
    ⟨0, I.zero_mem, IsIdempotentElem.zero⟩
  have hem : e ∈ I := he.1
  have hee : e * e = e := he.2
  have no (f : R) (hf : f ∈ I) (hfe : f * e = 0) (hff : IsIdempotentElem f) : f = 0 := by
    let g := e + f - e*f
    have heg : e*g = e := by
      unfold g
      rw [mul_sub, mul_add, ← mul_assoc, hee, add_sub_cancel_right]
    have hfg : f*g = f := by
      unfold g
      rw [mul_sub, mul_add, ← mul_assoc, hfe, hff.eq, zero_mul, zero_add, sub_zero]
    have hg : g ∈ s := by
      refine ⟨I.sub_mem (I.add_mem hem hf) (I.mul_mem_left _ hf), ?_⟩
      change (e + f - e*f) * g = e + f - e*f
      rw [sub_mul, add_mul, heg, hfg, mul_assoc, hfg]
    have sub : fixed e ≤ fixed g := by
      intro x hx
      change x*e = x at hx
      change x*g = x
      calc
        _ = (x*e)*g := by rw [hx]
        _ = x := by rw [mul_assoc, heg, hx]
    have hfix : f*e = f := (hmax hg sub) hfg
    exact hfix.symm.trans hfe
  refine ⟨e, hem, he.2, radical_of_left_nil (fun y => ?_)⟩
  let x := y * (a - a*e)
  have hx : x ∈ I := I.mul_mem_left y (I.sub_mem (Submodule.subset_span (Set.mem_singleton a))
    (I.mul_mem_left a hem))
  have hxe : x*e = 0 := by
    unfold x
    rw [mul_assoc, sub_mul, mul_assoc, hee, sub_self, mul_zero]
  obtain ⟨k, hk, hkk⟩ := idempotent_power x
  refine ⟨k, no (x^k) (I.pow_mem_of_mem hx k hk) ?_ hkk⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ, mul_assoc, hxe, mul_zero]

end Split

end LieProportions

end
end CommutingLifts
