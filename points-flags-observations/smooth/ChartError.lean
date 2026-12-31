import MinorError
import ZoomPolynomial

noncomputable section
namespace FlagRecovery.Smooth
open Matrix Finset

variable {ι κ : Type*}

theorem entry_bound [Fintype ι] {P : Matrix κ ι ℝ} {Q : Matrix ι ι ℝ} {K M : ℝ}
    (h : ∀ i j, |P i j| ≤ K) (g : ∀ i j, |Q i j| ≤ M) (i : κ) (j : ι) :
    |(P * Q) i j| ≤ Fintype.card ι * (K * M) := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => K * M) (fun l _ => ?_)).trans (by simp)
  rw [abs_mul]
  exact mul_le_mul (h _ _) (g _ _) (abs_nonneg _) ((abs_nonneg _).trans (h i l))

def sensitivity (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq κ] (K : ℝ) : ℝ :=
  cost κ (1 + Fintype.card ι * (K * K)) * (Fintype.card ι * K)

theorem chart_bound [LinearOrder ι] {s : ι → ℝ} (hp : ∀ a, 0 < s a)
    (hs : Antitone s) {x : Lower ι → ℝ} {K : ℝ} (hk : 1 ≤ K)
    (hx : ∀ l, |x l| ≤ K) (a b : ι) :
    |chart s x a b| ≤ K := by
  by_cases h : b < a
  · simp only [chart, Matrix.of_apply, dif_pos h, abs_mul, abs_of_pos (div_pos (hp a) (hp b))]
    exact (mul_le_mul_of_nonneg_right ((div_le_one (hp b)).2 (hs h.le))
      (abs_nonneg _)).trans (by rw [one_mul]; exact hx _)
  · by_cases hab : a = b
    · simpa [chart, h, hab] using hk
    · simpa [chart, h, hab] using (show 0 ≤ K by linarith)

theorem read_error [Fintype ι] [LinearOrder ι] [DecidableEq κ] [Fintype κ]
    {P Q : Matrix κ ι ℝ} {s : ι → ℝ} {x : Lower ι → ℝ} (J : κ → ι)
    {K δ : ℝ} (hp : ∀ a, 0 < s a) (hs : Antitone s) (hk : 1 ≤ K)
    (hx : ∀ l, |x l| ≤ K) (hd : 0 ≤ δ) (hP : ∀ i j, |P i j| ≤ K)
    (hQ : ∀ i j, |Q i j| ≤ K) (he : ∀ i j, |P i j - Q i j| ≤ δ) :
    |read P s J x - read Q s J x| ≤ sensitivity ι κ K * δ := by
  let T := chart s x
  have hT : ∀ i j, |T i j| ≤ K := chart_bound hp hs hk hx
  have hsub : ∀ i j, |(P-Q) i j| ≤ δ := he
  have b : 0 ≤ K := by linarith
  have kg : 1 ≤ 1 + (Fintype.card ι : ℝ) * (K * K) := by
    exact le_add_of_nonneg_right (by positivity)
  have hd' : 0 ≤ (Fintype.card ι : ℝ) * (δ * K) := by positivity
  have hbd (A : Matrix κ ι ℝ) (hA : ∀ i j, |A i j| ≤ K) (i j : κ) :
      |cols (A * T) J i j| ≤ 1 + (Fintype.card ι : ℝ) * (K * K) :=
    (entry_bound hA hT i (J j)).trans (le_add_of_nonneg_left zero_le_one)
  have herr (i j : κ) :
      |cols (P * T) J i j - cols (Q * T) J i j| ≤ (Fintype.card ι : ℝ) * (δ * K) := by
    have h := entry_bound hsub hT i (J j)
    rw [Matrix.sub_mul, Matrix.sub_apply] at h
    exact h
  refine (det_error _ _ kg hd' (hbd P hP) (hbd Q hQ) herr).trans ?_
  unfold sensitivity
  exact le_of_eq (by ring)

end FlagRecovery.Smooth
