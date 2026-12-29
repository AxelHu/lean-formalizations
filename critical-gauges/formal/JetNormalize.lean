import JetClass

/-! Uniform normalization of the pullbacks of a smooth reading
which is nonflat throughout K. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre

def Controlled (N : ℕ) (C : ℝ) (g : Point → ℝ) :=
  ∀ w : Path, ∃ c : ℝ, 0 < c ∧ Band N C (c • (g ∘ word w))

variable {K : Set Point} {g : Point → ℝ} {l N : ℕ} {δ : ℝ}

theorem uniform_nonflat (k : Attractor K) (d : ContDiff ℝ ∞ g)
    (nf : ∀ x ∈ K, NonflatAt g x) :
    ∃ l : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∃ n : ℕ, 0 < n ∧ n ≤ l ∧
      δ ≤ ‖iteratedFDeriv ℝ n g x‖ := by
  by_contra! fail
  have bad (j : ℕ) : ∃ x ∈ K, ∀ n : ℕ, 0 < n → n ≤ j →
      ‖iteratedFDeriv ℝ n g x‖ < 1/(j+1:ℝ) := fail j _ (by positivity)
  choose x inside small using bad
  obtain ⟨a,ha,φ,inc,lim⟩ := k.compact.tendsto_subseq inside
  obtain ⟨n,p,b⟩ := nf a ha
  have z := (d.continuous_iteratedFDeriv (nat_lt n).le).norm.continuousAt.tendsto.comp lim
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp inc.tendsto_atTop
  have u : ‖iteratedFDeriv ℝ n g a‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto z t
    filter_upwards [inc.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hj
    exact (small (φ j) n p hj).le
  exact b (norm_le_zero_iff.mp u)

theorem high_order (l : ℕ) :
    ∃ N : ℕ, 0 < N ∧ l ≤ N ∧ inverseCost^l * ((61/100:ℝ)^(N+1)) ≤ 1 := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 61/100)
    (by norm_num)
  have a := (t.comp (tendsto_add_atTop_nat 1)).const_mul (inverseCost^l)
  rw [mul_zero] at a
  obtain ⟨N,p,b,h⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop l).and
    (a.eventually (gt_mem_nhds zero_lt_one)))).exists
  exact ⟨N,p,b,h.le⟩

theorem factor (cut : inverseCost^l * ((61/100:ℝ)^(N+1)) ≤ 1)
    (w : Path) : (inverseCost^w.length)^l * ((61/100:ℝ)^w.length)^(N+1) ≤ 1 := by
  have p : 0 < inverseCost := zero_lt_one.trans_le cost_large
  have a := pow_le_one₀ (by positivity) cut (n := w.length)
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm l,mul_comm (N+1),pow_mul,pow_mul] at a
  exact a

theorem weight_lower (k : Attractor K) (d : ContDiff ℝ ∞ g)
    (low : ∀ x ∈ K, ∃ n : ℕ, 0 < n ∧ n ≤ l ∧ δ ≤ ‖iteratedFDeriv ℝ n g x‖)
    (lN : l ≤ N) (w : Path) :
    δ ≤ weight (g ∘ word w) N * (inverseCost^w.length)^l := by
  obtain ⟨n,p,b,s⟩ := low _ (k.in_word w k.start)
  have t := s.trans (lower_word d w n 0)
  have a : 0 < inverseCost := zero_lt_one.trans_le cost_large
  exact t.trans (mul_le_mul (single_le _ p (b.trans lN))
    (pow_le_pow_right₀ (one_le_pow₀ cost_large) b) (by positivity) (weight_nonneg _ _))

theorem controlled (k : Attractor K) (d : ContDiff ℝ ∞ g)
    (nf : ∀ x ∈ K, NonflatAt g x) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < N ∧ 0 ≤ C ∧ Controlled N C g := by
  obtain ⟨l,δ,p,low⟩ := uniform_nonflat k d nf
  obtain ⟨N,pN,b,cut⟩ := high_order l
  obtain ⟨A,pa,top⟩ := hull_cap d (N+1)
  refine ⟨N,A/δ,pN,by positivity,?_⟩
  intro w
  have loww := weight_lower k d low b w
  have nonzero : 0 < weight (g ∘ word w) N := by
    have a : 0 < inverseCost := zero_lt_one.trans_le cost_large
    exact pos_of_mul_pos_left (p.trans_le loww) (by positivity)
  apply normalize (d.comp (smooth_word w)) nonzero
  intro x hx
  have a := (upper_word d w (N+1) x).trans (mul_le_mul_of_nonneg_right
    (top w _ hx) (by positivity))
  refine a.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  have left := mul_le_mul_of_nonneg_left loww
    (show 0 ≤ A * ((61/100:ℝ)^w.length)^(N+1) by positivity)
  have right := mul_le_mul_of_nonneg_left (factor cut w)
    (show 0 ≤ A * weight (g ∘ word w) N by positivity)
  linarith only [left,right]

end Critical.Cantor.Jets
end
