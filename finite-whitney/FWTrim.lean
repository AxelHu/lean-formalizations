import FWDivided
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
open Polynomial
namespace FiniteWhitney

/-- A bound involving only distances. We ask about exactly j deletions
and only at points with more occurrences in the demand than among roots. -/
def DeletedBound (S L : Multiset ℝ) (M : ℝ) : Prop :=
  ∀ T R : Multiset ℝ, T + R = S → T.card + 1 = L.card →
    ∀ y : ℝ, S.count y < L.count y → allDist y R ≤ M

private lemma nearest_z_ne {L : Multiset ℝ} {x z : ℝ}
    (h : ∀ y ∈ x ::ₘ L, |x-z| ≤ |y-z|) (hz : x ≠ z) : z ∉ x ::ₘ L := by
  intro hm
  have he := h z hm
  rw [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at he
  exact hz he

lemma retain_nearest {S L : Multiset ℝ} {x z M : ℝ}
    (h : ∀ y ∈ x ::ₘ L, |x-z| ≤ |y-z|) (hz : x ≠ z)
    (hb : DeletedBound (z ::ₘ S) (x ::ₘ L) M) :
    DeletedBound S (x ::ₘ L) (M/|x-z|) := by
  intro T R he hc y hy
  have hmem := Multiset.count_pos.mp (Nat.zero_lt_of_lt hy)
  have hyz : y ≠ z := fun heq => nearest_z_ne h hz (heq ▸ hmem)
  have hp := hb T (z ::ₘ R) (by rw [Multiset.add_cons, he]) hc y
    (by rwa [Multiset.count_cons_of_ne hyz])
  rw [allDist_cons] at hp
  rw [le_div_iff₀' (abs_pos.mpr (sub_ne_zero.mpr hz))]
  exact (mul_le_mul_of_nonneg_right (h y hmem) (allDist_nonneg y R)).trans hp

lemma delete_nearest {S L : Multiset ℝ} {x z M : ℝ}
    (h : ∀ y ∈ x ::ₘ L, |x-z| ≤ |y-z|)
    (hb : DeletedBound (z ::ₘ S) (x ::ₘ L) M) : DeletedBound S L M := by
  intro T R he hc y hy
  apply hb (z ::ₘ T) R (by rw [Multiset.cons_add, he]) (by simp only [Multiset.card_cons, hc]) y
  by_cases hz : x = z
  · subst z
    simp only [Multiset.count_cons]
    omega
  have hmem := Multiset.count_pos.mp (Nat.zero_lt_of_lt hy)
  have hyz : y ≠ z := fun heq =>
    nearest_z_ne h hz (Multiset.mem_cons.mpr (Or.inr (heq ▸ hmem)))
  rw [Multiset.count_cons_of_ne hyz, Multiset.count_cons]
  omega

private lemma constant_divided (L : Multiset ℝ) {M : ℝ} (hm : 0 ≤ M)
    (hb : DeletedBound 0 L M) :
    |divided L (rootPoly 0)| ≤ ((0 : ℕ).choose (L.card-1) : ℝ) * M := by
  by_cases hL : L = 0
  · simpa [hL] using hm
  have hp := Multiset.card_pos.mpr hL
  have he : (1 : ℝ[X]) %ₘ rootPoly L = 1 :=
    (modByMonic_eq_self_iff (rootPoly_monic L)).mpr (by
      rw [degree_one, rootPoly_degree]
      exact_mod_cast hp)
  rw [rootPoly_zero, divided, he, coeff_one]
  by_cases h : L.card - 1 = 0
  · obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hL
    have hu := hb 0 0 (by simp) (by rw [Multiset.card_zero]; omega) x
      (by simpa using Multiset.count_pos.mpr hx)
    simpa [h] using hu
  · rw [if_neg h, abs_zero]
    positivity

/-- The constant is the exact binomial coefficient from the product rule.
No distinctness assumption occurs, even between the two multisets. -/
theorem divided_upper (S L : Multiset ℝ) {M : ℝ} (hm : 0 ≤ M)
    (hb : DeletedBound S L M) :
    |divided L (rootPoly S)| ≤ (S.card.choose (L.card - 1) : ℝ) * M := by
  induction S using Multiset.induction_on generalizing L M with
  | empty => exact constant_divided L hm hb
  | cons z S ih =>
    by_cases hL : L = 0
    · rw [hL, divided_empty, abs_zero]
      positivity
    obtain ⟨x, hx, h⟩ := Multiset.exists_min_image (fun y => |y - z|) hL
    obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx
    have h₁ : |(x-z) * divided (x ::ₘ T) (rootPoly S)| ≤ (S.card.choose T.card : ℝ) * M := by
      by_cases hz : x = z
      · rw [hz, sub_self, zero_mul, abs_zero]
        positivity
      have hd := ih _ (div_nonneg hm (abs_nonneg _)) (retain_nearest h hz hb)
      rw [Multiset.card_cons, Nat.add_sub_cancel] at hd
      rw [abs_mul, mul_comm, ← le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hz)), mul_div_assoc]
      exact hd
    rw [rootPoly_cons, divided_step, Multiset.card_cons, Multiset.card_cons,
      Nat.add_sub_cancel]
    by_cases ht : T = 0
    · rw [ht, divided_empty, add_zero]
      simpa [ht] using h₁
    obtain ⟨k,hk⟩ : ∃ k, T.card = k + 1 := Nat.exists_eq_succ_of_ne_zero
      (Multiset.card_pos.mpr ht).ne'
    have h₂ := ih _ hm (delete_nearest h hb)
    rw [hk, Nat.add_sub_cancel] at h₂
    rw [hk] at h₁
    rw [hk, Nat.choose_succ_succ, Nat.cast_add, add_mul, add_comm (_ * M)]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end FiniteWhitney
