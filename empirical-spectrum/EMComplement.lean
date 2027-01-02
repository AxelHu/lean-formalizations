import EMEnergy

/-! # A coordinate slice controls the entire complement of the cone -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

variable {α : Type*}

/-- Each site may use its own witnessing coordinate. No bounds are needed
for the joint level sets of several coordinates. -/
theorem outside (s : Finset α) (p : α → ℕ) (z : α → ℂ) {ζ : ℂ} {Q h M : ℕ}
    (hp : IsPrimitiveRoot ζ Q) (hq : 0 < Q) (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (hw : ∀ i ∈ s, ∃ (b a r : ℕ) (k w : α → ℕ),
      0 < b ∧ b^a ∣ Q ∧ b^r ∣ h ∧ ¬ b^(r+1) ∣ h ∧ k i+r < a ∧
      (∀ j ∈ s, p j = b^(k j)*w j ∧ Nat.Coprime b (w j)) ∧
      (s.filter fun j => k j = k i).card ≤ M) :
    (∑ l ∈ range Q, ‖∑ i ∈ s, z i * (ζ^(h*p i))^l‖^2) ≤ (s.card:ℝ) * (M * (Q:ℝ)) := by
  apply square s (fun i => h*p i) z hp hq hz
  intro i hi
  obtain ⟨b,a,r,k,w,hb,ha,hr,hr',hi',hval,hcard⟩ := hw i hi
  refine le_trans (card_le_card ?_) hcard
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj,?_⟩
  change h * p i ≡ h * p j [MOD Q] at he
  rw [(hval i hi).1,(hval j hj).1] at he
  exact (same_level hb hr hr' ha hi' (hval i hi).2 (hval j hj).2 he).symm

/-- The exceptional grid points can be discarded using only a second moment. -/
theorem exceptional (f : ℕ → ℂ) (Q : ℕ) (e : ℝ) :
    (((range Q).filter fun l => e ≤ ‖f l‖^2).card:ℝ) * e ≤
      ∑ l ∈ range Q, ‖f l‖^2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum (g := fun l => ‖f l‖^2) (fun _ hl => (mem_filter.mp hl).2)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

end Empirical
