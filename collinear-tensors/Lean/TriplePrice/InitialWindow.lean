module
public import TriplePrice.MarkedExchange

/-!
# A common positive step for all anchor levels

At any sufficiently small positive step, every minimizer was already a
minimizer at zero. We retain all ties, not a designated pivot order.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile

open Finset Function

theorem small_common {ι : Type*} (s : Finset ι) {P : ι → ℝ → Prop}
    (h : ∀ i, ∃ a : ℝ, 0 < a ∧ ∀ t, 0 < t → t ≤ a → P i t) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ t, 0 < t → t ≤ a → ∀ i ∈ s, P i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert i s _ ih =>
    obtain ⟨a, ha, ha'⟩ := h i
    obtain ⟨b, hb, hb', hs⟩ := ih
    refine ⟨min a b, lt_min ha hb, (min_le_right ..).trans hb', ?_⟩
    intro t ht ht' j hj
    obtain ⟨h₁, h₂⟩ := le_min_iff.mp ht'
    rcases mem_insert.mp hj with rfl | hj
    · exact ha' t ht h₁
    exact hs t ht h₂ j hj

theorem preserve_comparisons {I : Type*} [Fintype I] (p q : I → ℝ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ t, 0 < t → t ≤ a → ∀ i j,
      p i < p j → p i + t * q i < p j + t * q j := by
  let P := fun (e : I × I) (t : ℝ) =>
    p e.1 < p e.2 → p e.1 + t * q e.1 < p e.2 + t * q e.2
  have h (e : I × I) : ∃ a : ℝ, 0 < a ∧ ∀ t, 0 < t → t ≤ a → P e t := by
    by_cases he : p e.1 < p e.2
    · have hd : 0 < |q e.1 - q e.2| + 1 := by linarith [abs_nonneg (q e.1 - q e.2)]
      refine ⟨(p e.2 - p e.1) / (|q e.1 - q e.2| + 1),
        div_pos (sub_pos.mpr he) hd, fun t ht ht' _ => ?_⟩
      have ht₁ := (le_div_iff₀ hd).mp ht'
      have ht₂ := mul_le_mul_of_nonneg_left (le_abs_self (q e.1 - q e.2)) ht.le
      linarith
    exact ⟨1, zero_lt_one, fun _ _ _ h' => (he h').elim⟩
  obtain ⟨a, ha, ha', hs⟩ := small_common univ h
  exact ⟨a, ha, ha', fun t ht ht' i j => hs t ht ht' (i,j) (mem_univ _)⟩

variable {ι C K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def line (b d : C → ℝ) (t : ℝ) (x : C) := b x + t * d x

theorem score_line (w : Value K) (A : Matrix ι C K) (b d : C → ℝ) (t : ℝ) (f : ι → C) :
    score w A (line b d t) f = score w A b f + t * ∑ i, d (f i) := by
  simp [score, line, sum_add_distrib, mul_sum, add_assoc]

def Persists (w : Value K) (A : Matrix ι C K) (b d : C → ℝ) (Z : C → ℕ) (t : ℝ) :=
  ∀ {k : ℕ} {u v : ℝ} {f : ι → C}, Minimum w A b Z k u →
    Minimum w A (line b d t) Z k v →
    Attains w A (line b d t) Z k v f → Attains w A b Z k u f

theorem persistence [Fintype C] (w : Value K) (A : Matrix ι C K)
    (b d : C → ℝ) (Z : C → ℕ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ t, 0 < t → t ≤ a → Persists w A b d Z t := by
  classical
  obtain ⟨a, ha, ha', h⟩ := preserve_comparisons (score w A b) (fun f => ∑ i, d (f i))
  refine ⟨a, ha, ha', ?_⟩
  intro t ht ht' k u v f hu hv hf
  obtain ⟨hn, hl, he⟩ := hf
  refine ⟨hn, hl, le_antisymm ?_ (hu.2 _ hn hl)⟩
  by_contra! hlt
  obtain ⟨g, hg, hg', hgu⟩ := hu.1
  have hs := h t ht ht' g f (hgu.trans_lt hlt)
  rw [← score_line, ← score_line, he] at hs
  exact hs.not_ge (hv.2 _ hg hg')

end TriplePrice.Profile
