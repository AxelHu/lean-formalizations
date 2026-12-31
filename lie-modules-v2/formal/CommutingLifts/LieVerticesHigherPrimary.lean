module

public import CommutingLifts.LieVerticesHigherFirstRestriction
public import CommutingLifts.LieVerticesHigherResidues

/-!
# The full p-primary part of a square-free-exponent group
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Residue

variable (p : ℕ) (A : Type) [AddCommGroup A]

def primary : Submodule ℤ A where
  carrier := {x | ∃ k : ℕ, p^k • x = 0}
  zero_mem' := ⟨0,smul_zero _⟩
  add_mem' := by
    rintro x y ⟨i,hi⟩ ⟨j,hj⟩
    refine ⟨i+j,?_⟩
    rw [smul_add,pow_add,mul_smul,mul_smul,smul_comm (p^i) (p^j) x,hi,hj,
      smul_zero,smul_zero,zero_add]
  smul_mem' := by
    rintro r x ⟨i,h⟩
    exact ⟨i,(smul_comm _ _ x).trans (by rw [h,smul_zero])⟩

theorem primary_eq (hp : p.Prime) (he : Squarefree (AddMonoid.exponent A)) :
    primary p A = KilledSub (p : ℤ) A := by
  ext x
  change (∃ k : ℕ, p^k • x = 0) ↔ (p : ℤ) • x = 0
  rw [Nat.cast_smul_eq_nsmul]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
    have hd : addOrderOf x ∣ AddMonoid.exponent A :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr
        (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp (dvd_refl _) x)
    have ht : i ≤ 1 := by
      by_contra! h
      apply (Nat.squarefree_iff_prime_squarefree.mp he) p hp
      rw [← sq]
      exact (Nat.pow_dvd_pow p (show 2 ≤ i by omega)).trans (hi ▸ hd)
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero,hi]
    exact (Nat.pow_dvd_pow p ht).trans (by rw [pow_one])
  intro h
  exact ⟨1,by rwa [pow_one]⟩

@[instance_reducible] def primaryModule (hp : p.Prime) (he : Squarefree (AddMonoid.exponent A)) :
    Module (ZMod p) (primary p A) :=
  AddCommGroup.zmodModule (fun x => by
    apply Subtype.ext
    have h : (p : ℤ) • x.val = 0 := (show x.val ∈ KilledSub (p : ℤ) A by
      rw [← primary_eq p A hp he]
      exact x.property)
    rw [Nat.cast_smul_eq_nsmul] at h
    exact h)

end Residue

end
end CommutingLifts.LieVertices.Higher
