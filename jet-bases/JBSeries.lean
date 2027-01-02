import JBField

noncomputable section
open Finset Filter Topology
namespace JetBases

open Polynomial

/-- A bound stable under adjoining any number of roots in [-1/2,1/2]. -/
def Envelope (P : ℝ[X]) := ∀ n : ℕ, |P.coeff n| ≤ 2^n

lemma envelope_X_pow (m : ℕ) : Envelope (X^m) := by
  intro n
  rw [coeff_X_pow]
  split
  · rw [abs_one]
    exact one_le_pow₀ (by norm_num)
  · rw [abs_zero]
    positivity

theorem Envelope.adjoin {P : ℝ[X]} (h : Envelope P) {x : ℝ} (hx : |x| ≤ 1/2) :
    Envelope ((X - C x) * P) := by
  intro k
  rw [sub_mul, coeff_sub, coeff_C_mul]
  have h₀ := mul_le_mul hx (h k) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₀
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, zero_sub, abs_neg]
    linarith
  | succ n =>
    rw [coeff_X_mul]
    refine (abs_sub _ _).trans ?_
    rw [pow_succ] at h₀ ⊢
    linarith [h n]

lemma Envelope.rootPower {P : ℝ[X]} (h : Envelope P) {x : ℝ} (hx : |x| ≤ 1/2)
    (p : ℕ) : Envelope ((X - C x)^p * P) := by
  induction p with
  | zero => simpa
  | succ p ih =>
    rw [pow_succ', mul_assoc]
    exact ih.adjoin hx

lemma Envelope.term {P : ℝ[X]} (hp : Envelope P) (t : ℝ) (ht : 0 < t)
    (k l : ℕ) : |translateTerm P.coeff t k l| ≤ 4^l * t^(l-k) := by
  rw [translateTerm, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (pow_pos ht _)]
  have hc : (l.choose k : ℝ) ≤ 2^l := by exact_mod_cast Nat.choose_le_two_pow l k
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos ht _).le
  refine (mul_le_mul hc (hp l) (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_pow]
  norm_num

lemma taylor_sum {P : ℝ[X]} (t : ℝ) (k L : ℕ) (hL : P.natDegree < L) :
    (taylor t P).coeff k = trunc P.coeff t L k := by
  rw [taylor_coeff, hasseDeriv_apply, eval_sum]
  simp only [eval_monomial, Polynomial.sum, trunc, translateTerm]
  apply sum_subset
  · intro l hl
    exact mem_range.mpr ((le_natDegree_of_ne_zero (mem_support_iff.mp hl)).trans_lt hL)
  · intro l _ hl
    simp [not_not.mp (mt mem_support_iff.mpr hl)]

theorem taylor_tail {P : ℝ[X]} (hp : Envelope P) {t : ℝ}
    (ht : 0 < t) (hu : t ≤ 1/6) {s k : ℕ} (hk : k ≤ s) :
    |(taylor t P).coeff k - trunc P.coeff t s k| ≤ 3 * 4^s * t^(s-k) := by
  let L := s + P.natDegree + 1
  have hL : P.natDegree < L := by unfold L; omega
  have hs : s ≤ L := by unfold L; omega
  rw [taylor_sum t k L hL, trunc, trunc, ← sum_range_add_sum_Ico _ hs,
      add_comm, add_sub_cancel_right, sum_Ico_eq_sum_range]
  have hg : (∑ i ∈ range (L-s), (4*t)^i) ≤ 3 := by
    have h₀ := geom_sum_mul_neg (4*t) (L-s)
    have hx : 0 ≤ ∑ i ∈ range (L-s), (4*t)^i := by positivity
    nlinarith [pow_nonneg (by positivity : 0 ≤ 4*t) (L-s)]
  calc
    _ ≤ ∑ i ∈ range (L-s), (4^s * t^(s-k)) * (4*t)^i := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (hp.term _ ht k (s+i)).trans ?_
      rw [show s+i-k = s-k+i by omega, pow_add, pow_add, mul_pow]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hg (by positivity :
        0 ≤ 4^s * t^(s-k))).trans (le_of_eq (by ring))

def polyJet (R : Sites) (P : ℝ[X]) : Jet :=
  ⟨P.coeff, fun i => (taylor (R.r i) P).coeff⟩

theorem poly_bound (R : Sites) {P : ℝ[X]} (hp : Envelope P) (m : ℕ) :
    BoundedAt R (polyJet R P) m (3 * 4^m) := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro k hk
    refine (hp k).trans ?_
    have h : (2:ℝ)^k ≤ 4^m := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (2:ℝ) ≤ 4) k).trans (pow_le_pow_right₀ (by norm_num) hk)
    linarith [abs_nonneg (P.coeff k), hp k]
  intro s hs k hk i
  refine (taylor_tail hp (R.pos i) (R.small i) hk).trans ?_
  have hi := R.pos i
  gcongr
  norm_num

theorem poly_whitney (R : Sites) {P : ℝ[X]} (hp : Envelope P) : Whitney R (polyJet R P) :=
  fun m => ⟨_, poly_bound R hp m⟩

end JetBases
