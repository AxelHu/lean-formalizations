import FWMonomials

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d n l : ℕ} {δ : ℝ}

/-- Squared Euclidean distance, with no square roots needed in the test. -/
def d2 (x y : Fin d → ℝ) : ℝ := (x-y) ⬝ᵥ (x-y)

/-- The dot product at the anchor recovered from three squared distances. -/
def entry (a x y : Fin d → ℝ) : ℝ :=
  (d2 x a + d2 y a - d2 x y) / 2

lemma entry_eq (a x y : Fin d → ℝ) : entry a x y = (x-a) ⬝ᵥ (y-a) := by
  simp only [entry, d2, sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm a x, dotProduct_comm a y, dotProduct_comm y x]
  ring

def distanceMatrix (l : ℕ) (a : Fin d → ℝ) (b : ι → Fin d → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ k ∈ range (l+1), entry a (b i) (b j) ^ k

def samples (l : ℕ) (a : Fin d → ℝ) (b : ι → Fin d → ℝ) : Matrix ι (Words d l) ℝ :=
  Matrix.of fun i => features l (b i - a)

/-- A finite test involving only the coordinates through their pairwise distances. -/
def distanceTest (n l : ℕ) (a : Fin d → ℝ) (b : ι → Fin d → ℝ) (δ ε : ℝ) : Prop :=
  doubles (distanceMatrix l a b + δ • (1 : Matrix ι ι ℝ))
    (distanceMatrix n a b) ((d+n).choose n) ε

omit [DecidableEq ι] [Fintype ι] in
lemma samples_gram (l : ℕ) (a : Fin d → ℝ) (b : ι → Fin d → ℝ) :
    samples l a b * (samples l a b)ᵀ = distanceMatrix l a b := by
  ext i j
  rw [mul_apply']
  change features l (b i - a) ⬝ᵥ features l (b j - a) =
    ∑ k ∈ range (l+1), entry a (b i) (b j) ^ k
  rw [feature_dot, entry_eq]

omit [DecidableEq ι] [Fintype ι] in
lemma samples_inclusion (hle : n ≤ l) (a : Fin d → ℝ) (b : ι → Fin d → ℝ) :
    samples l a b * inclusion d hle = samples n a b := by
  ext i j
  rw [mul_apply']
  change (features l (b i - a)) ⬝ᵥ Pi.single (liftWord d hle j) (1:ℝ) = _
  rw [dotProduct_single, mul_one]
  rfl

lemma distanceTest_iff (hle : n ≤ l) (a : Fin d → ℝ) (b : ι → Fin d → ℝ) (δ ε : ℝ) :
    distanceTest n l a b δ ε ↔ doubles (gram (samples l a b) δ)
      ((samples l a b * inclusion d hle) * (samples l a b * inclusion d hle)ᵀ)
      (Fintype.card (Words d n)) ε := by
  rw [samples_inclusion, gram, samples_gram, samples_gram, words_card]
  rfl

lemma inclusion_eval (hle : n ≤ l) (c : Words d l → ℝ) (i : Words d n) :
    (inclusion d hle).col i ⬝ᵥ c = c (liftWord d hle i) := by
  change Pi.single (liftWord d hle i) (1 : ℝ) ⬝ᵥ c = _
  rw [single_dotProduct, one_mul]

theorem distanceTest_estimate (hle : n ≤ l) {a : Fin d → ℝ} {b : ι → Fin d → ℝ}
    {ε : ℝ} (hδ : 0 < δ) (ht : distanceTest n l a b δ ε) (c : Words d l → ℝ) :
    ∑ i : Words d n, c (liftWord d hle i) ^ 2 ≤
      2 * ((d+n).choose n : ℝ) * ε * cost (samples l a b) δ c c := by
  have h := sample_bound _ _ (inclusion_orthogonal hle) hδ
    ((distanceTest_iff hle a b δ ε).mp ht) c
  simpa only [words_card, inclusion_eval] using h

theorem distanceTest_of_estimates (hle : n ≤ l) (a : Fin d → ℝ) (b : ι → Fin d → ℝ)
    {s ε : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (he : ((d+n).choose n : ℝ) * s ≤ 2 * ε)
    (hb : ∀ i : Words d n, ∀ c : Words d l → ℝ,
      c (liftWord d hle i) ^ 2 ≤ s * cost (samples l a b) δ c c) :
    distanceTest n l a b δ ε := by
  rw [distanceTest_iff hle]
  apply determinant_of_bounds _ _ (inclusion_orthogonal hle) hδ hs
  · rwa [words_card]
  · simpa only [inclusion_eval] using hb

end FiniteWhitney
