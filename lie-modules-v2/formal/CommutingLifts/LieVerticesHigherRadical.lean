module

public import CommutingLifts.LieVerticesHigherExcess

/-!
# The complementary scalar for each primary factor
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Primary

variable {A : Type} [AddCommGroup A] (n : ℕ)

abbrev Index (n : ℕ) := {p // p ∈ n.primeFactors}

def other (p : Index n) := ∏ r ∈ n.primeFactors.erase p.val, r

theorem prime (p : Index n) : p.val.Prime :=
  (Nat.mem_primeFactors.mp p.property).1

theorem product (p : Index n) :
    p.val * other n p = ∏ r ∈ n.primeFactors, r :=
  mul_prod_erase _ (fun r => r) p.property

theorem coprime (p : Index n) : p.val.Coprime (other n p) := by
  refine (prime n p).coprime_iff_not_dvd.mpr ?_
  intro h
  have hd := Nat.mul_dvd_mul_left p.val h
  rw [product] at hd
  exact (Nat.squarefree_iff_prime_squarefree.mp
    (Nat.squarefree_prod_primeFactors n)) p.val (prime n p) hd

variable (h : ∀ x : A, (∏ r ∈ n.primeFactors, r) • x = 0)

def project (p : Index n) : A →ₗ[ℤ] KilledSub (p.val : ℤ) A :=
  ((other n p) • (LinearMap.id : A →ₗ[ℤ] A)).codRestrict _ fun x => by
    change (p.val : ℤ) • ((other n p) • x) = 0
    rw [Nat.cast_smul_eq_nsmul,← mul_smul,product,h]

def projections : A →ₗ[ℤ] ((p : Index n) → KilledSub (p.val : ℤ) A) :=
  LinearMap.pi (project n h)

theorem injective (hn : n ≠ 0) : Function.Injective (projections n h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra he
  have h₁ : addOrderOf x ≠ 1 := fun e => he (by
    have k := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf x ∣ 1 by rw [e])
    simpa using k)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
  have h₂ := hd.trans ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h x)).trans
    (Nat.prod_primeFactors_dvd n))
  let q : Index n := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,h₂,hn⟩⟩
  have hq : other n q • x = 0 := congrArg Subtype.val (congrFun hx q)
  exact ((prime n q).coprime_iff_not_dvd.mp (coprime n q))
    (hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hq))

end Primary

end
end CommutingLifts.LieVertices.Higher
