import NearbyInverse

/-! Nonflat readings on the moving compact set and the uniform
normalization for each fixed degree. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

def Controlled (z : Params) (N : ℕ) (C : ℝ) (g : Point → ℝ) :=
  ∀ w : Path, ∃ c : ℝ, 0 < c ∧ Band N C (c • (g ∘ act z w))

variable {K : Set Point} {g : Point → ℝ} {l N : ℕ} {δ : ℝ}

theorem uniform_nonflat (k : IsCompact K) (d : ContDiff ℝ ∞ g)
    (nf : ∀ x ∈ K, NonflatAt g x) :
    ∃ l : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∃ n : ℕ, 0 < n ∧ n ≤ l ∧
      δ ≤ ‖iteratedFDeriv ℝ n g x‖ := by
  by_contra! fail
  have bad (j : ℕ) : ∃ x ∈ K, ∀ n : ℕ, 0 < n → n ≤ j →
      ‖iteratedFDeriv ℝ n g x‖ < 1/(j+1:ℝ) := fail j _ (by positivity)
  choose x inside small using bad
  obtain ⟨a,ha,φ,inc,lim⟩ := k.tendsto_subseq inside
  obtain ⟨n,p,b⟩ := nf a ha
  have z := (d.continuous_iteratedFDeriv (nat_lt n).le).norm.continuousAt.tendsto.comp lim
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp inc.tendsto_atTop
  have u : ‖iteratedFDeriv ℝ n g a‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto z t
    filter_upwards [inc.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hj
    exact (small (φ j) n p hj).le
  exact b (norm_le_zero_iff.mp u)

theorem hull_cap (s : Small z) (smooth : ContDiff ℝ ∞ g) (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w : Path, ∀ x ∈ hull, ‖iteratedFDeriv ℝ n g (act z w x)‖ ≤ L := by
  have r : 0 ≤ radius+3 := by linarith only [radius_pos]
  obtain ⟨x,_,h⟩ := (isCompact_closedBall (0:Point) (radius+3)).exists_isMaxOn
    ⟨_,mem_closedBall_self r⟩ (smooth.continuous_iteratedFDeriv (nat_lt n).le).norm.continuousOn
  refine ⟨‖iteratedFDeriv ℝ n g x‖,norm_nonneg _,?_⟩
  intro w y hy
  apply h
  have a := (s.dist_word w y 0).trans (mul_le_of_le_one_left dist_nonneg
    (pow_le_one₀ (by norm_num) (by norm_num)))
  exact mem_closedBall.mpr ((dist_triangle _ (act z w 0) _).trans
    (add_le_add (a.trans (mem_closedBall.mp hy)) (mem_closedBall.mp (s.in_Q w zero_Q))))

theorem weight_lower (s : Small z) (d : ContDiff ℝ ∞ g)
    (low : ∀ x ∈ s.limitSet, ∃ n : ℕ, 0 < n ∧ n ≤ l ∧ δ ≤ ‖iteratedFDeriv ℝ n g x‖)
    (lN : l ≤ N) (w : Path) :
    δ ≤ Jets.weight (g ∘ act z w) N * (inverseCost^w.length)^l := by
  obtain ⟨n,p,b,u⟩ := low _ (s.maps w s.start)
  have t := u.trans (lower_word s d w n 0)
  have a : 0 < inverseCost := zero_lt_one.trans_le cost_large
  exact t.trans (mul_le_mul (single_le _ p (b.trans lN))
    (pow_le_pow_right₀ (one_le_pow₀ cost_large) b) (by positivity) (weight_nonneg _ _))

theorem controlled (s : Small z) (d : ContDiff ℝ ∞ g)
    (nf : ∀ x ∈ s.limitSet, NonflatAt g x) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < N ∧ 0 ≤ C ∧ Controlled z N C g := by
  obtain ⟨l,δ,p,low⟩ := uniform_nonflat s.compact d nf
  obtain ⟨N,pN,b,cut⟩ := high_order l
  obtain ⟨A,pa,top⟩ := hull_cap s d (N+1)
  refine ⟨N,A/δ,pN,by positivity,?_⟩
  intro w
  have loww := weight_lower s d low b w
  have nonzero : 0 < Jets.weight (g ∘ act z w) N := by
    have a : 0 < inverseCost := zero_lt_one.trans_le cost_large
    exact pos_of_mul_pos_left (p.trans_le loww) (by positivity)
  apply normalize (d.comp (smooth_act z w)) nonzero
  intro x hx
  have a := (upper_word s d w (N+1) x).trans (mul_le_mul_of_nonneg_right
    (top w _ hx) (by positivity))
  refine a.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  have left := mul_le_mul_of_nonneg_left loww
    (show 0 ≤ A * ((61/100:ℝ)^w.length)^(N+1) by positivity)
  have right := mul_le_mul_of_nonneg_left (factor cut w)
    (show 0 ≤ A * Jets.weight (g ∘ act z w) N by positivity)
  linarith only [left,right]

theorem degree_controlled (s : Small z) (h : Degree N g)
    (nf : ∀ x ∈ s.limitSet, NonflatAt g x) : Controlled z N 0 g := by
  intro w
  let f := g ∘ act z w
  have smooth : ContDiff ℝ ∞ f := h.smooth.comp (smooth_act z w)
  have high (x : Point) : iteratedFDeriv ℝ (N+1) f x = 0 := by
    unfold f
    rw [jet_word z h.smooth,h.high]
    ext
    rfl
  have pos : 0 < Jets.weight f N := by
    obtain ⟨n,pn,nz⟩ := nf _ (s.maps w s.start)
    have dn : n ≤ N := by
      by_contra! lt
      cases n with
      | zero => omega
      | succ n => exact nz ((h.mono (show N ≤ n by omega)).high _)
    have u := lower_word s h.smooth w n 0
    have a : 0 < inverseCost := zero_lt_one.trans_le cost_large
    exact (pos_of_mul_pos_left ((norm_pos_iff.mpr nz).trans_le u) (by positivity)).trans_le
      (single_le _ pn dn)
  apply normalize smooth pos
  intro x _
  rw [high,norm_zero,zero_mul]

theorem degree_affine (A : End) (b : Point) (h : Degree N g) :
    Degree N (g ∘ (fun u => A u + b)) := by
  refine ⟨h.smooth.comp (by fun_prop),?_⟩
  intro x
  rw [affine_jet A b h.smooth,h.high]
  ext
  rfl

end Critical.Cantor.Near
end
