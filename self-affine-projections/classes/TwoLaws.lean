import ExceptionalSets
import PowerComparison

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

variable {L θ R η : ℝ}

/-- In higher rank, the grid tests need only cover part of the
low-density event. An exponentially small complement measured by the
second law suffices. All constants can be chosen uniformly when the
geometric data vary with the displayed numerical bounds fixed. -/
theorem two_laws (hd : 0 < δ) (hd' : δ < 1) (hc : 0 < C) (hb : 0 < β)
    (ht : 0 < τ) (hh : 0 < H) (l₀ : ℕ) (s : Finset ι) (hs : s.Nonempty)
    (ha : 0 < a) (hB : 0 ≤ B) (hk : 0 < K)
    (hv : 0 < V) (hl : 0 ≤ L) (hθ : 0 < θ) (hr : 0 < R) (hη : 0 < η) :
    ∃ b > (0 : ℝ), ∃ M > (0 : ℝ), ∀ {α : Type} [MeasurableSpace α]
        {μ ν : Measure α} {F : Set α} {T : ι → Grid α} {g : α → ℝ},
      Cover μ F s T V → MeasurableSet F → ν F ≠ ⊤ → ν.real F ≤ R →
      (∀ x, 0 ≤ g x) → Measurable g → IntegrableOn g F μ →
      (∀ D, D ⊆ F → MeasurableSet D → ν.real D ≤ L * (μ.real D)^θ) →
      (∀ n : ℕ, ∃ S ⊆ low F g K n, MeasurableSet S ∧
        frequent μ S s T δ C β H τ l₀ (a*n-B) ∧
        ν.real (low F g K n \ S) ≤ R * exp (-(n*η))) →
      (∀ᵐ x ∂ν, x ∈ F → 0 < g x) ∧
      IntegrableOn (fun x => g x ^ (-b)) F ν ∧
      (∫ x in F, g x ^ (-b) ∂ν) ≤ M ∧
      ∀ A ⊆ F, MeasurableSet A →
        ν.real A ≤ (M+L) * (∫ x in A, g x ∂μ) ^ (θ*b/(θ+b)) := by
  obtain ⟨c,hc',D,hD,main⟩ := many_tests hd hd' hc hb ht hh l₀ s hs ha hB
  let k := min (c*θ) η
  let J := L * (V*D)^θ + R
  have hk' : 0 < k := lt_min (mul_pos hc' hθ) hη
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hJ : R ≤ J := le_add_of_nonneg_left
    (mul_nonneg hl (rpow_nonneg (mul_pos hv hD').le _))
  let b := k/2/K
  have hp : 0 < b := by unfold b; positivity
  have hm : K*b < k := by
    rw [show K*b = k/2 from mul_div_cancel₀ _ hk.ne']
    linarith
  have hm' : 0 < majorant K b k J := by
    have hq := sub_pos.mpr (exp_lt_one_iff.mpr (sub_neg.mpr hm))
    have hJ' := hr.trans_le hJ
    unfold majorant
    positivity
  refine ⟨b,hp,majorant K b k J,hm',?_⟩
  intro α inst μ ν F T g h hf hn hr' h0 hg hi hu ht'
  have htail (n : ℕ) : ν.real (low F g K n) ≤ J * exp (-(n*k)) := by
    obtain ⟨S,he,hs',hfr,hx⟩ := ht' n
    have he' : low F g K n ⊆ F := fun _ hx' => hx'.1
    have hw := main h (he.trans he') hs' hfr
    exact transfer_tail he' he hs' hl hθ hr.le (mul_pos hv hD').le hw hx hu
  obtain ⟨hpos,hint,hb'⟩ :=
    inverse_moment hf hn hg (hr'.trans hJ) hk' hk htail hp hm
  exact ⟨hpos,hint,hb',fun _ he hs' => Comparison.power h.finite hn h0 hg hi
    hpos hint hb' hθ hp hl hu he hs'⟩

end Grid
end FlagRecovery.Density
