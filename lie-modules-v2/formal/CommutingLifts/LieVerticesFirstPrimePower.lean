module
public import CommutingLifts.LieVerticesFirstYoung

/-!
# Collapse the prime coordinates for the full symmetric group, including degree one.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Smith Dynkin
namespace LieLattice

variable {n p : ℕ} {D : Type}

theorem power_other (hp : p.Prime) {k : ℕ}
    (h : n = p^k) (q : Nat.Primes) (hne : q.val ≠ p) :
    powerIndicator n q.val = 0 := by
  refine ite_eq_right ?_
  rintro ⟨j,hj,he⟩
  have hd := dvd_pow_self q.val hj.ne'
  rw [← he,h] at hd
  exact hne ((Nat.prime_dvd_prime_iff_eq q.property hp).mp (q.property.dvd_of_dvd_pow hd))

def power_at (hp : p.Prime) {k : ℕ} (hk : 0 < k) (h : n = p^k) :
    SumAt (powerIndicator n) ≃ₗ[ℤ] ZMod p := by
  let b : Unit ↪ Nat.Primes := ⟨fun _ => ⟨p,hp⟩,fun _ _ _ => Subsingleton.elim _ _⟩
  let M (q : Nat.Primes) := Fin (powerIndicator n q.val) → ZMod q.val
  have outside (q : Nat.Primes) (hq : q ∉ Set.range b) : Subsingleton (M q) := by
    have hne : q.val ≠ p := fun e => hq ⟨(),Subtype.ext e.symm⟩
    unfold M
    rw [power_other hp h q hne]
    infer_instance
  let e : SumAt (powerIndicator n) ≃ₗ[ℤ] (Unit → (Fin (powerIndicator n p) → ZMod p)) :=
    finite_support b M outside
  have he : powerIndicator n p = 1 := ite_eq_left ⟨k,hk,h⟩
  exact (((e.trans (LinearEquiv.funUnique Unit ℤ _)).trans
    (LinearEquiv.funCongrLeft ℤ (ZMod p) (finCongr he.symm))).trans
    (LinearEquiv.funUnique (Fin 1) ℤ _))

theorem power_none (h : ∀ q : Nat.Primes, ¬∃ j : ℕ, 0 < j ∧ n = q.val^j) :
    Subsingleton (SumAt (powerIndicator n)) := by
  have hz (q : Nat.Primes) :
      Subsingleton (Fin (powerIndicator n q.val) → ZMod q.val) := by
    rw [powerIndicator,ite_eq_right (h q)]
    infer_instance
  exact ⟨fun _ _ => DirectSum.ext_component ℤ (fun q => (hz q).elim _ _)⟩

end LieLattice

end LieVertices

end
end CommutingLifts
