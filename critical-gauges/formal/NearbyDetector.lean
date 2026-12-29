import NearbyLimits

/-! A single detector on any compact subfamily of the chart,
including all resonant parameters in that subfamily. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

variable {Z : ℕ → Params}

def probe (z : Params) (g : Point → ℝ) (w : Path) :=
  fderiv ℝ g (act z w 0) (lin z w ex)

variable {N : ℕ} {C : ℝ} {g : ℕ → Point → ℝ}

theorem first_small (h : Small z) (seq : Tendsto Z atTop (𝓝 z)) (all : ∀ j, Small (Z j))
    (pN : 0 < N) (pc : 0 ≤ C) (b : ∀ j, Band N C (g j))
    (miss : ∀ w, Tendsto (fun j => probe (Z j) (g j) w) atTop (𝓝 0))
    (w : Path) :
    Tendsto (fun j => iteratedFDeriv ℝ 1 (g j) (act (Z j) w 0)) atTop (𝓝 0) := by
  obtain ⟨L,_,l⟩ := lipschitz_band N pc
  obtain ⟨M,mp,m⟩ := lower_caps N pc 2 (by omega) (by omega)
  have t := first_limit h seq all mp (fun j => fderiv ℝ (g j))
    (fun j x hx => (l _ (b j)).1 x (Q_sub hx))
    (fun j _ hx _ hy => scalar2_lip (b j).smooth (fun y h => m _ (b j) y (Q_sub h)) hx hy)
    miss w
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [norm_iteratedFDeriv_one]
  exact tendsto_zero_iff_norm_tendsto_zero.mp t

theorem jets_small (h : Small z) (seq : Tendsto Z atTop (𝓝 z)) (all : ∀ j, Small (Z j))
    (pc : 0 ≤ C) (b : ∀ j, Band N C (g j))
    (miss : ∀ w, Tendsto (fun j => probe (Z j) (g j) w) atTop (𝓝 0))
    (n : ℕ) (pn : 0 < n) (cap : n ≤ N) (w : Path) :
    Tendsto (fun j => iteratedFDeriv ℝ n (g j) (act (Z j) w 0)) atTop (𝓝 0) := by
  induction n,pn using Nat.le_induction generalizing w with
  | base => exact first_small h seq all cap pc b miss w
  | succ n _ ih =>
    obtain ⟨L,_,l⟩ := lower_caps N pc (n+1) (by omega) (by omega)
    obtain ⟨M,mp,m⟩ := lower_caps N pc (n+2) (by omega) (by omega)
    letI : FiniteDimensional ℝ (Tensor n) := tensor_fd n
    have t := higher_limit h seq all mp (fun j => iteratedFDeriv ℝ n (g j))
      (fun j => (b j).smooth.differentiable_iteratedFDeriv (nat_lt n))
      (M := L)
      (fun j x hx => by rw [norm_fderiv_iteratedFDeriv]; exact l _ (b j) x (Q_sub hx))
      (fun j _ hx _ hy => jet2_lip (b j).smooth (fun y h => m _ (b j) y (Q_sub h)) hx hy)
      (ih (by omega)) w
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [← norm_fderiv_iteratedFDeriv]
    exact tendsto_zero_iff_norm_tendsto_zero.mp t

structure Patch (P : Set Params) : Prop where
  compact : IsCompact P
  small : ∀ z ∈ P, Small z

theorem patch_near : ∃ P : Set Params, P ∈ 𝓝 base ∧ Patch P := by
  obtain ⟨r,pr,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nearby
  exact ⟨_,closedBall_mem_nhds _ pr,isCompact_closedBall _ _,fun _ e => inc e⟩

variable {P : Set Params}

theorem Patch.detect (k : Patch P) (N : ℕ) (pc : 0 ≤ C) :
    ∃ J : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ P, ∀ f, Band N C f →
      ∃ w : Path, w.length ≤ J ∧ δ ≤ |probe z f w| := by
  by_contra! fail
  have bad (j : ℕ) : ∃ z ∈ P, ∃ f, Band N C f ∧
      ∀ w : Path, w.length ≤ j → |probe z f w| < 1/(j+1:ℝ) := fail j _ (by positivity)
  choose Z inside f good tiny using bad
  obtain ⟨z,hz,φ,inc,t⟩ := k.compact.tendsto_subseq inside
  have miss (w : Path) : Tendsto (fun j => probe (Z j) (f j) w) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop w.length] with j hj
    exact (tiny j w hj).le
  have small (i : ℕ) (hi : i ∈ Finset.range N) :
      Tendsto (fun j => ‖iteratedFDeriv ℝ (i+1) (f (φ j)) 0‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (jets_small (g := f ∘ φ) (k.small _ hz) t (fun j => k.small _ (inside (φ j))) pc
        (fun j => good (φ j)) (fun w => (miss w).comp inc.tendsto_atTop)
        (i+1) (by omega) (Finset.mem_range.mp hi) [])
  have u : Tendsto (fun j => Jets.weight (f (φ j)) N) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero,Jets.weight] using tendsto_finset_sum (Finset.range N) small
  simp_rw [fun j => (good j).unit] at u
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds u)

end Critical.Cantor.Near
end
