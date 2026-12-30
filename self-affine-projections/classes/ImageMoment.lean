import FrequentTests

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


open Resolution Real Layers

variable {ι : Type} {s : Finset ι} {T : ι → Grid α} {F : Set α}
    {g : α → ℝ} {V δ C β H τ B K a : ℝ} {l₀ : ℕ}

theorem many_tests (hd : 0 < δ) (hd' : δ < 1) (hc : 0 < C) (hb : 0 < β)
    (ht : 0 < τ) (hh : 0 < H) (l₀ : ℕ) (s : Finset ι) (hs : s.Nonempty)
    (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ c > (0 : ℝ), ∃ D ≥ (1 : ℝ), ∀ {α : Type} [MeasurableSpace α] {μ : Measure α}
        {F E : Set α} {T : ι → Grid α} {V : ℝ} {n : ℕ},
      Cover μ F s T V → E ⊆ F → MeasurableSet E →
      frequent μ E s T δ C β H τ l₀ (a*n-B) →
      μ.real E ≤ (V*D) * exp (-(n*c)) := by
  obtain ⟨c,hc',main⟩ := exp_marks hd hd' hc hb ht hh l₀ s hs
  refine ⟨a*c, mul_pos ha hc', exp (B*c),
    one_le_exp_iff.mpr (mul_nonneg hB hc'.le), ?_⟩
  intro α inst μ F E T V n h he hm ht'
  refine (main h he hm ht').trans_eq ?_
  rw [mul_assoc, ← exp_add, show -(a*n-B)*c = B*c + -(n*(a*c)) by ring]

/-- Scalar inverse moment once a fixed proportion of scales admits
regular tests against the low-density event. The constants are chosen
before the grid, measure, set and density. -/
theorem image_moment (hd : 0 < δ) (hd' : δ < 1) (hc : 0 < C) (hb : 0 < β)
    (ht : 0 < τ) (hh : 0 < H) (l₀ : ℕ) (s : Finset ι) (hs : s.Nonempty)
    (ha : 0 < a) (hB : 0 ≤ B) (hk : 0 < K) :
    ∃ b > (0 : ℝ), ∃ L > (0 : ℝ), ∀ {α : Type} [MeasurableSpace α]
        {μ : Measure α} {F : Set α} {T : ι → Grid α} {V : ℝ} {g : α → ℝ},
      Cover μ F s T V → MeasurableSet F → Measurable g →
      (∀ n : ℕ, frequent μ (low F g K n) s T δ C β H τ l₀ (a*n-B)) →
      (∀ᵐ x ∂μ, x ∈ F → 0 < g x) ∧
      IntegrableOn (fun x => g x ^ (-b)) F μ ∧
      (∫ x in F, g x ^ (-b) ∂μ) ≤ V * L := by
  obtain ⟨c,hc',D,hD,main⟩ := many_tests hd hd' hc hb ht hh l₀ s hs ha hB
  let b := (c/2) / K
  have hp : 0 < b := by unfold b; positivity
  have hl : K*b < c := by
    rw [show K*b = c/2 from mul_div_cancel₀ _ hk.ne']
    linarith
  have hL : 0 < majorant K b c D := by
    have hq := sub_pos.mpr (exp_lt_one_iff.mpr (sub_neg.mpr hl))
    have hD' : 0 < D := zero_lt_one.trans_le hD
    unfold majorant
    positivity
  refine ⟨b,hp,majorant K b c D,hL,?_⟩
  intro α inst μ F T V g h hf hg hmark
  have hv := h.volume.trans (le_mul_of_one_le_right h.size_pos.le hD)
  have htail (n : ℕ) := main h (show low F g K n ⊆ F from fun _ hx => hx.1)
    (low_meas hf hg) (hmark n)
  have he := inverse_moment hf h.finite hg hv hc' hk htail hp hl
  rw [show majorant K b c (V*D) = V * majorant K b c D by unfold majorant; ring] at he
  exact he

end Grid
end FlagRecovery.Density
