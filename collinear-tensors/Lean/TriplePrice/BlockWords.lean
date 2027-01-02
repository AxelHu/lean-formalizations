module
public import TriplePrice.BlockContent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


variable {A Γ J : Type*} [Fintype A] [AddCommMonoid Γ] [Fintype J]


variable {γ : A → Γ}

def words (b : Block γ) : Finset (Fin b.n → A) := by
  classical
  exact univ.filter fun w => ∑ j, γ (w j) = b.total

theorem words_iff (b : Block γ) (w : Fin b.n → A) :
    w ∈ words b ↔ ∑ j, γ (w j) = b.total := by
  classical
  simp [words]

theorem realize (b : Block γ) {r : A → ℕ} (h : Admissible b r) :
    ∃ w ∈ words b, ∀ m : A → ℝ, ∑ j, m (w j) = ∑ a, (r a : ℝ) * m a := by
  have hc : Fintype.card (Fin b.n) = Fintype.card ((a : A) × Fin (r a)) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp [h.1]
  let p := Fintype.equivOfCardEq hc
  refine ⟨fun j => (p j).1, ?_, ?_⟩
  · rw [words_iff, Equiv.sum_comp p (fun x => γ x.1), Fintype.sum_sigma]
    simp only [sum_const, card_univ, Fintype.card_fin]
    exact h.2
  intro m
  rw [Equiv.sum_comp p (fun x => m x.1), Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem words_nonempty (b : Block γ) : (words b).Nonempty := by
  obtain ⟨r,hr⟩ := b.supported
  obtain ⟨w,hw,_⟩ := realize b (r := r) hr
  exact ⟨w,hw⟩

theorem count_word (b : Block γ) (w : Fin b.n → A) (hw : w ∈ words b) :
    ∃ r, Admissible b r ∧ ∀ m : A → ℝ, ∑ j, m (w j) = ∑ a, (r a : ℝ) * m a := by
  classical
  let r (a : A) := (univ.filter fun j => w j = a).card
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · have h := sum_fiberwise univ w (fun _ => (1 : ℕ))
    simpa [r] using h
  · rw [← (words_iff b w).mp hw, ← sum_fiberwise univ w]
    apply sum_congr rfl
    intro a _
    unfold r
    rw [← sum_const]
    exact sum_congr rfl fun j hj => congrArg γ (mem_filter.mp hj).2.symm
  intro m
  rw [← sum_fiberwise univ w]
  apply sum_congr rfl
  intro a _
  unfold r
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun j hj => congrArg m (mem_filter.mp hj).2

def word_cost (m : A → ℝ) (b : Block γ) (w : Fin b.n → A) :=
  (b.n : ℝ)⁻¹ * ∑ j, m (w j)

/-- The empirical expression for content is exactly the largest word
cost at that length and total, including the torsion coordinates. -/
theorem max_word (m : A → ℝ) (b : Block γ) :
    IsGreatest (word_cost m b '' (words b : Set (Fin b.n → A))) (blockContent m b) := by
  have he {w : Fin b.n → A} {r : A → ℕ}
      (h : ∑ j, m (w j) = ∑ a, (r a : ℝ) * m a) :
      word_cost m b w = content m (empirical b.n r) := by
    simp only [word_cost, h, mul_sum, content, empirical, mul_assoc]
  constructor
  · obtain ⟨r,hr,hc⟩ := (block_max m b).1
    obtain ⟨w,hw,hu⟩ := realize b hr
    exact ⟨w,hw,(he (hu m)).trans hc⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨r,hr,hu⟩ := count_word b w hw
  exact (he (hu m)).trans_le ((block_max m b).2 r hr)

def square (q : A → ℝ) (b : Block γ) := ∑ w ∈ words b, ∏ j, q (w j)

theorem square_pos (q : A → ℝ) (hq : ∀ a, 0 < q a) (b : Block γ) :
    0 < square q b :=
  sum_pos (fun _ _ => prod_pos fun _ _ => hq _) (words_nonempty b)

theorem square_bound (q : A → ℝ) (hq : ∀ a, 0 < q a) (b : Block γ) :
    square q b ≤ (∑ a, q a)^b.n := by
  have h := Fintype.prod_sum (fun (_ : Fin b.n) a => q a)
  rw [prod_const, card_univ, Fintype.card_fin] at h
  rw [h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun _ _ _ => (prod_pos fun _ _ => hq _).le

end TriplePrice.Mean
