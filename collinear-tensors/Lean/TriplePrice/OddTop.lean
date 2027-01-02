module
public import TriplePrice.RowProducts

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

open Finset
variable {K I : Type*} [Field K] [CharZero K] {p : ℕ}

variable {e e' g k N : ℕ} {c c' a b : ℝ}
variable (H : Level (I → K)) {z v α μ ρ : I → K} {u u' : ℕ → I → K}

def topFactor {R : Type*} [CommRing R] (z : R) (p g : ℕ) (u u' : ℕ → R)
    (c : ℝ) (μ Y Z : R) :=
  if c ≤ B p then (divided (z^p) g u' (Y^p) - (Z-1)) * μ
  else row z g p u Y μ

omit [CharZero K] in
theorem power_digit (η : I → K) (X : I → Fin p) :
    charPow η X ^ p = charPow (η^p) X := by
  funext i
  simp only [charPow,Pi.pow_apply,← pow_mul,Nat.mul_comm (X i).val p]

omit [CharZero K] in
theorem power_position {η : I → K} (hη : (η^p)^p=1)
    (X U : I → Fin p) (s t : ℕ) :
    let L := η^s*charPow (η^p) U
    let Z := (η^p)^t * charPow (η^p) X
    L^p = (η^p)^s ∧ (update L η X t)^p = (η^p)^s*Z := by
  intro L Z
  have hp₁ : charPow (η^p) U ^ p = 1 := by
    rw [power_digit,hη]
    funext i
    simp [charPow]
  have hp₂ : L^p = (η^p)^s := by
    unfold L
    rw [mul_pow,hp₁,mul_one,← pow_mul,Nat.mul_comm,pow_mul]
  refine ⟨hp₂,?_⟩
  rw [update,mul_pow,hp₂,mul_pow,power_digit,← pow_mul η t,Nat.mul_comm t p,pow_mul]

theorem odd_top (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : B p/2 < c)
    (hu : smallUnits H p) (X U : I → Fin p) (s t : ℕ)
    (hx : H.ok (digit X) (-c')) (hU : H.ok (digit U) (-(A p-c)))
    (hk : k < g) (hr : RootData H z g u (B p) (C p))
    (hr' : RootData H (z^p) g u' (A p) (B p)) (hξ : ((z^g)^p)^p = 1)
    (hμ : H.ok μ (if c ≤ B p then -A p else -(((p:ℝ)-1)*B p+c))) :
    let η := z^g
    let ξ := η^p
    let L := η^s * charPow ξ U
    let Z := ξ^t * charPow ξ X
    let top := topFactor z p g u u' c μ
    ∃ ε : ℝ, 0 < ε ∧ H.Close ε
      (top (z^k*L) 1) (top (z^k*update L η X t) Z) := by
  intro η ξ L Z top
  have hη : (z^p)^g=ξ := by unfold ξ η;rw [← pow_mul,Nat.mul_comm,pow_mul]
  by_cases hd : c ≤ B p
  · rw [ite_eq_left hd] at hμ
    have hl := (h.weak_side hp he he' hc).1
    have hi := power_row H hp h.hc'.le hl.le hu X s t hx u' hk hr' μ hμ
    obtain ⟨hL,hZ⟩ := power_position hξ X U s t
    have h₁ : (z^k)^p = (z^p)^k := by rw [← pow_mul,Nat.mul_comm,pow_mul]
    refine ⟨B p,(levels_pos (by omega : 2 ≤ p)).2.1,?_⟩
    unfold top topFactor
    rw [ite_eq_left hd,ite_eq_left hd,sub_self,sub_zero,mul_pow (z^k) L,
      mul_pow (z^k) (update L η X t),h₁,hL,hZ]
    rw [hη] at hi
    exact hi
  · rw [ite_eq_right hd] at hμ
    have hA := hr'.level
    rw [hη] at hA
    have hi := high_row H hp he he' h (lt_of_not_ge hd) hu X U s t hx hU u hk hr hA μ hμ
    unfold top topFactor
    rw [ite_eq_right hd,ite_eq_right hd]
    exact ⟨_,hi.1,hi.2⟩

end TriplePrice.Charged
