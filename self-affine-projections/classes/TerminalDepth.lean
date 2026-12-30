import WitnessConversion

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


open Real

theorem terminal_room {β δ C : ℝ} (hb : 0 < β) (hd : 0 < δ)
    {M N : ℕ} :
    ∃ L : ℕ, N + M ≤ L ∧ ∀ i ∈ Finset.range N, ∀ B ∈ G.levels i,
      0 < μ.real (B ∩ E) →
      (C/2) * exp (-(((L-i:ℕ):ℝ)*β)) * μ.real B ≤ δ/8 * μ.real (B ∩ E) := by
  have ht : ∀ᶠ L : ℕ in atTop, ∀ i ∈ Finset.range N, ∀ B ∈ G.levels i,
      0 < μ.real (B ∩ E) →
      (C/2) * exp (-(((L-i:ℕ):ℝ)*β)) * μ.real B ≤ δ/8 * μ.real (B ∩ E) := by
    apply (eventually_all_finset _).mpr
    intro i _
    apply (eventually_all_finset _).mpr
    intro B hB
    by_cases he : 0 < μ.real (B ∩ E)
    · have hsub : Tendsto (fun L : ℕ => L-i) atTop atTop := by
        apply tendsto_atTop.mpr
        intro k
        filter_upwards [eventually_ge_atTop (k+i)] with L hL
        omega
      have hh : Tendsto (fun L : ℕ => ((L-i:ℕ):ℝ) * β) atTop atTop :=
        Tendsto.atTop_mul_const hb (tendsto_natCast_atTop_atTop.comp hsub)
      have hx := ((tendsto_exp_neg_atTop_nhds_zero.comp hh).const_mul (C/2)).mul_const (μ.real B)
      have hz : C/2 * 0 * μ.real B < δ/8 * μ.real (B ∩ E) := by
        simp only [mul_zero,zero_mul]
        positivity
      filter_upwards [hx.eventually_lt_const hz] with L ha
      exact fun _ => ha.le
    · exact Eventually.of_forall (fun _ h' => (he h').elim)
  exact ((eventually_ge_atTop (N+M)).and ht).exists

def paymentMark (G : Grid α) (b : ℕ → α → ℝ) (N L i : ℕ) (A : Set α) :=
  if i < N then b i (G.pick L A) else 0

theorem sum_marks (h : G.Valid μ) (hE : MeasurableSet E) (he : E ⊆ G.root)
    {N : ℕ} (hn : N ≤ L) {b : ℕ → α → ℝ} (hf : ∀ i < N, G.flat i (b i)) :
    (∑ A ∈ (G.tree L).root, weight μ E A *
      ∑ i ∈ Finset.range L, G.paymentMark b N L i A) =
      ∑ i ∈ Finset.range N, ∫ x in E, b i x ∂μ := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs : (Finset.range N) ⊆ (Finset.range L) := Finset.range_mono hn
  refine Eq.trans (Finset.sum_subset hs ?_).symm ?_
  · intro i _ hi
    have hi' : ¬ i < N := fun h' => hi (Finset.mem_range.mpr h')
    simp [paymentMark, hi']
  · refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hh := event_integral h G.full hE (Nat.zero_le L)
      ((hf i hi').mono (hi'.le.trans hn))
    rw [sub_root,inter_eq_self_of_subset_right he] at hh
    simpa only [paymentMark,if_pos hi'] using hh

end Grid
end FlagRecovery.Density
