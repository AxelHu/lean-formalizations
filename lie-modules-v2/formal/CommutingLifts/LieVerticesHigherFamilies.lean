module

public import CommutingLifts.LieVerticesHigherSeriesLaw

/-!
# Both closed generating laws are preserved by the line sequence
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Series

open PowerSeries Profile

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]

def size (p n : ℕ) := ∏ j ∈ range n, (p^(j+1) - 1)

theorem size_step (p n : ℕ) : size p (n+1) = (p^(n+1)-1) * size p n := by
  rw [size,size,prod_range_succ,mul_comm]

abbrev Plain (ρ : Rep R G A) (p a : ℕ) (q : R) :=
  Law ρ p q (if a = 0 then 1 else 0) (P p a) 0

/-- The parameter a is the rank *minus one*. -/
abbrev Twist (ρ : Rep R G A) (p a : ℕ) (q : R) :=
  Law ρ p q (size p a) ((1-X) * P p (a+1)) (X * P p (a+1))

variable {ρ : Rep R G A} {p a : ℕ} {q : R}

theorem plain_series (l : Plain ρ p (a+1) q) :
    positive l.f = X * P p (a+1) * (1 + X)⁻¹ ∧ positive l.g = 0 := by
  simpa only [ite_eq_right (Nat.succ_ne_zero a),Nat.cast_zero,sub_zero,mul_zero,zero_mul]
    using l.series

theorem twist_series (l : Twist ρ p a q) :
    positive l.f = X * ((1-X) * P p (a+1) - (size p a : PS)) * (1 + X)⁻¹ ∧
    positive l.g = X^2 * P p (a+1) * (1+X)⁻¹ := by
  simpa only [pow_two,mul_assoc] using l.series

variable {B I L : Type} [CommGroup B] [Fintype B] [Fintype I] [AddCommGroup L]
    [Module R L] {χ : Option I → G →* B} {κ : Rep R (G × B) L}
    [IsDomain R] [IsPrincipalIdealRing R] [Finite G] [Free R A] [Module.Finite R A]
    (e : Line.Sequence χ ρ κ) (s : B) (hs : Generates s)
    (hb : Fintype.card B = p) (hp : IsSMulRegular A (p : R)) (hd : q ∣ (p : R))

def plain_step (hi : Fintype.card I + 1 = p^a) (l : Plain ρ p a q) :
    Plain κ p (a+1) q := by
  have hk : Fintype.card I * (if a = 0 then 1 else 0) = (if a+1 = 0 then 1 else 0) := by
    by_cases h : a = 0
    · rw [h,pow_zero] at hi
      simp [h,show Fintype.card I = 0 by omega]
    simp [h]
  have z := l.extend e s hs (congrArg Nat.cast hb) hp hd
  rw [hk,hi,← P_step,mul_zero] at z
  exact z

def twist_step (hi : Fintype.card I + 1 = p^(a+1)) (l : Twist ρ p a q) :
    Twist κ p (a+1) q := by
  have z := l.extend e s hs (congrArg Nat.cast hb) hp hd
  have hk : Fintype.card I * size p a = size p (a+1) := by
    rw [size_step,← hi,Nat.add_sub_cancel]
  rw [hk,hi,mul_left_comm _ (1-X),mul_left_comm _ X,← P_step] at z
  exact z

end Series

end
end CommutingLifts.LieVertices.Higher
