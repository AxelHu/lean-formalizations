module
public import TriplePrice.DiagonalCells
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Likelihood comparison for the two active digits

The finite stochastic comparison is over any ordered field. The user
supplies the three rate parameters of the geometric laws, with the
channel rate between the two input rates. No logarithms or limiting
distributions enter the argument.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Square

open Finset
open scoped Classical
variable {S : Type*} [Field S] [LinearOrder S] [IsStrictOrderedRing S]

/-- A set carries less probability when every inside/outside likelihood
ratio is smaller. The probabilities need not have full support. -/
theorem event_le {A : Type*} (s : Finset A) (E : A → Prop) [DecidablePred E]
    (p q : A → S) (hp : ∑ i ∈ s, p i = 1) (hq : ∑ i ∈ s, q i = 1)
    (h : ∀ i ∈ s, E i → ∀ j ∈ s, ¬ E j → p i * q j ≤ q i * p j) :
    ∑ i ∈ s with E i, p i ≤ ∑ i ∈ s with E i, q i := by
  have hx :
      (∑ i ∈ s with E i, p i) * (∑ j ∈ s with ¬ E j, q j) ≤
      (∑ i ∈ s with E i, q i) * (∑ j ∈ s with ¬ E j, p j) := by
    rw [sum_mul, sum_mul]
    apply sum_le_sum
    intro i hi
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro j hj
    exact h i (mem_filter.mp hi).1 (mem_filter.mp hi).2 j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  have hp' := (sum_filter_add_sum_filter_not s E p).trans hp
  have hq' := (sum_filter_add_sum_filter_not s E q).trans hq
  rw [show (∑ j ∈ s with ¬ E j, p j) = 1 - ∑ i ∈ s with E i, p i from
    eq_sub_of_add_eq' hp', show (∑ j ∈ s with ¬ E j, q j) = 1 - ∑ i ∈ s with E i, q i from
    eq_sub_of_add_eq' hq'] at hx
  linarith only [hx]

/-- Constants may include arbitrary normalizing factors. -/
theorem geometric_ratio (a b C D : S) (hb : 0 ≤ b) (hba : b ≤ a)
    (hc : 0 ≤ C) (hd : 0 ≤ D) {i j : ℕ} (h : i ≤ j) :
    (C * a^i) * (D * b^j) ≤ (D * b^i) * (C * a^j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have hu : 0 ≤ C*a^i*(D*b^i) :=
    mul_nonneg (mul_nonneg hc (pow_nonneg (hb.trans hba) _)) (mul_nonneg hd (pow_nonneg hb _))
  rw [pow_add, pow_add]
  calc
    _ = C*a^i*(D*b^i)*b^d := by ring
    _ ≤ C*a^i*(D*b^i)*a^d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba d) hu
    _ = _ := by ring

def cellMass (n : ℕ) (J : Finset ℕ) (a b : ℕ → S) : S :=
  ∑ z ∈ cells n J, a z.1 * b z.2

omit [LinearOrder S] [IsStrictOrderedRing S] in
theorem cellMass_rows (n : ℕ) (J : Finset ℕ) (a b : ℕ → S) :
    cellMass n J a b = ∑ x ∈ range (n+1),
      a x * ∑ y ∈ range (n+1) with chosen n J x y, b y := by
  unfold cellMass cells
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro x _
  rw [sum_filter, mul_sum]
  exact sum_congr rfl fun i _ => by simp [mul_ite]

omit [LinearOrder S] [IsStrictOrderedRing S] in
theorem cellMass_cols (n : ℕ) (J : Finset ℕ) (a b : ℕ → S) :
    cellMass n J a b = ∑ y ∈ range (n+1),
      (∑ x ∈ range (n+1) with chosen n J x y, a x) * b y := by
  unfold cellMass cells
  rw [sum_filter, sum_product, sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_filter, sum_mul]
  exact sum_congr rfl fun i _ => by simp [ite_mul]

variable {n : ℕ} {J : Finset ℕ}

omit [LinearOrder S] [IsStrictOrderedRing S] in
theorem equal_rate (hj : ∀ j ∈ J, j ≤ n)
    (b : ℕ → S) (B u : S) (hu : ∀ i, b i = B * u^i)
    (hb : ∑ i ∈ range (n+1), b i = 1) :
    cellMass n J b b = ∑ j ∈ J, b j := by
  have he (s : Finset (ℕ × ℕ)) :
      ∑ z ∈ s, b z.1 * b z.2 = ∑ z ∈ s, B^2 * u^(z.1+z.2) := by
    apply sum_congr rfl
    intro z _
    rw [hu, hu, pow_add]
    ring
  unfold cellMass
  rw [he, sum_levels hj (fun d => B^2 * u^d), ← he, sum_product]
  simp only [← mul_sum, hb, mul_one]

/-- Complete two-digit probability bound, including diagonal counting,
for arbitrary geometric distributions of the indicated rates. -/
theorem geometric_square (hj : ∀ j ∈ J, j ≤ n)
    (a b c : ℕ → S) (A B C r t s : S)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hst : s ≤ t) (htr : t ≤ r)
    (h1 : ∀ i, a i = A*r^i) (h2 : ∀ i, b i = B*t^i) (h3 : ∀ i, c i = C*s^i)
    (ha : ∑ i ∈ range (n+1), a i = 1)
    (hb : ∑ i ∈ range (n+1), b i = 1)
    (hc : ∑ i ∈ range (n+1), c i = 1) :
    cellMass n J a c ≤ ∑ j ∈ J, b j := by
  have ht := hs.trans hst
  calc
    cellMass n J a c ≤ cellMass n J b c := by
      rw [cellMass_cols, cellMass_cols]
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_right _ (by rw [h3]; exact mul_nonneg hC (pow_nonneg hs _))
      apply event_le _ _ a b ha hb
      intro i _ hi j _ hj'
      have he : i ≤ j := le_of_not_gt fun h => hj' (chosen_left hj y h.le hi)
      rw [h1, h2, h2, h1]
      exact geometric_ratio r t A B ht htr hA hB he
    _ ≤ cellMass n J b b := by
      rw [cellMass_rows, cellMass_rows]
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (by rw [h2]; exact mul_nonneg hB (pow_nonneg ht _))
      apply event_le _ _ c b hc hb
      intro i _ hi j hj' hnj
      have he : j ≤ i :=
        le_of_not_gt fun h => hnj (chosen_right x h.le (Nat.le_of_lt_succ (mem_range.mp hj')) hi)
      rw [h3, h2, h2, h3, mul_comm (C*s^i), mul_comm (B*t^i)]
      exact geometric_ratio t s B C hs hst hB hC he
    _ = _ := equal_rate hj b B t h2 hb

end TriplePrice.Square
