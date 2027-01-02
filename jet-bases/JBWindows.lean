import JBSeries

noncomputable section
open Finset Filter Topology
namespace JetBases

open Polynomial
variable (R : Sites)

/-- All earlier roots enter the polynomial, so there is no spatial
cutoff and no bound on the number of factors. -/
def earlier (p j : ℕ) : ℝ[X] :=
  ∏ i ∈ range j, (X - C (R.r i))^p

def probe (A p j : ℕ) : ℝ[X] := X^A * earlier R p (j+1)

lemma earlier_succ (p j : ℕ) :
    earlier R p (j+1) = earlier R p j * (X - C (R.r j))^p := by
  simp [earlier, prod_range_succ]

theorem envelope_probe (A p j : ℕ) : Envelope (probe R A p j) := by
  suffices h : ∀ k : ℕ, Envelope (X^A * earlier R p k) from h (j+1)
  intro k
  induction k with
  | zero => simpa [earlier] using envelope_X_pow A
  | succ k ih =>
    rw [earlier_succ, ← mul_assoc, mul_comm]
    exact ih.rootPower (by rw [abs_of_pos (R.pos k)]; linarith [R.small k]) p

lemma zero_coeff_probe {A k : ℕ} (hk : k < A) (p j : ℕ) :
    (probe R A p j).coeff k = 0 := by
  rw [probe, coeff_X_pow_mul', if_neg (not_le.mpr hk)]

lemma vanishing_translate {P : ℝ[X]} {t : ℝ} {p k : ℕ} (hk : k < p)
    (h : (X - C t)^p ∣ P) : (taylor t P).coeff k = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
      coeff_X_pow_mul', if_neg (not_le.mpr hk)]

theorem vanishing_site (A p j : ℕ) {i k : ℕ} (hi : i ≤ j) (hk : k < p) :
    (polyJet R (probe R A p j)).site i k = 0 := by
  apply vanishing_translate hk
  unfold probe earlier
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi))) _

lemma lower_prod (j : ℕ) : R.r j ≤ ∏ i ∈ range j, R.r i := by
  induction j with
  | zero => simpa using (R.ltOne 0).le
  | succ j ih =>
    rw [prod_range_succ, R.next, sq]
    exact mul_le_mul_of_nonneg_right ih (R.pos _).le

lemma lower_gap {j i : ℕ} (hi : i < j) : R.r i ^ 2 ≤ |R.r j - R.r i| := by
  have h := R.anti.antitone (Nat.succ_le_of_lt hi)
  rw [R.next] at h
  refine le_trans ?_ (neg_le_abs _)
  nlinarith [R.small i, R.pos i]

lemma lower_earlier (p j : ℕ) :
    R.r j ^ (2*p) ≤ |(earlier R p j).eval (R.r j)| := by
  have h : R.r j ≤ ∏ i ∈ range j, R.r i := lower_prod R j
  calc
    _ ≤ (∏ i ∈ range j, R.r i) ^ (2*p) := pow_le_pow_left₀ (R.pos j).le h _
    _ = ∏ i ∈ range j, (R.r i^2)^p := by rw [pow_mul, prod_pow, prod_pow]
    _ ≤ _ := by
      rw [earlier, eval_prod, Finset.abs_prod]
      apply Finset.prod_le_prod
      · intro i _
        positivity
      intro i hi
      rw [eval_pow, eval_sub, eval_X, eval_C, abs_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) (lower_gap R (mem_range.mp hi)) _

/-- Exact multiplicity at the last site, with a uniform lower bound
for the first coefficient which need not vanish. -/
theorem probe_peak (A p j : ℕ) :
    R.r j ^ (A+2*p) ≤ |(polyJet R (probe R A p j)).site j p| := by
  change _ ≤ |(taylor _ _).coeff p|
  rw [probe, earlier_succ, ← mul_assoc, taylor_mul, taylor_pow, map_sub,
      taylor_X, taylor_C, add_sub_cancel_right, coeff_mul_X_pow', if_pos le_rfl,
      Nat.sub_self, taylor_coeff_zero, eval_mul, eval_pow, eval_X, abs_mul, abs_pow,
      abs_of_pos (R.pos _), pow_add]
  exact mul_le_mul_of_nonneg_left (lower_earlier R p j) (pow_pos (R.pos _) _).le

end JetBases
