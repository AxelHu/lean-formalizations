import CommonInput.Stack

/-! Recovery of a fixed kernel or point from separated consecutive windows. -/

noncomputable section

namespace CommonInput

namespace Rigid

open Filter
open scoped Topology

/-- Consecutive height windows, both for the anchored point and for
the projector. The target is required to be the same in every window. -/
theorem separated_limit {X : Type*} [MetricSpace X] (z : X) (p : ℕ → X)
    (err sep : ℕ → ℝ)
    (small : Tendsto err atTop (𝓝 0))
    (near : ∀ᶠ n in atTop, dist z (p n) ≤ err n)
    (apart : ∀ᶠ n in atTop, p n ≠ p (n+1) → sep n ≤ dist (p n) (p (n+1)))
    (saving : ∀ᶠ n in atTop, err n + err (n+1) < sep n) :
    ∀ᶠ n in atTop, p n = z := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (near.and (apart.and saving))
  have same (n : ℕ) (h : N ≤ n) : p n = p (n+1) := by
    by_contra hd
    obtain ⟨ha,hb,hc⟩ := hN n h
    rw [dist_comm] at ha
    have via := (dist_triangle (p n) z (p (n+1))).trans
      (add_le_add ha (hN (n+1) (Nat.le.step h)).1)
    exact hc.not_ge ((hb hd).trans via)
  have fixed (n : ℕ) (hn : N ≤ n) : p n = p N := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact (same n h).symm.trans ih
  have atN : p N = z := by
    by_contra h
    have hpos := dist_pos.mpr (Ne.symm h)
    obtain ⟨m,hm,lt⟩ := ((eventually_ge_atTop N).and
      (small.eventually (gt_mem_nhds hpos))).exists
    have hd := (hN m hm).1
    rw [fixed m hm] at hd
    exact lt.not_ge hd
  exact eventually_atTop.mpr ⟨N,fun n hn => (fixed n hn).trans atN⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Data of one selected class. The uniform small-test bound comes
from probabilistic non-concentration in the paper. The kernel
conditioning bound and approximation come from finite minors. -/
structure Window (J K : Submodule ℝ E) (t L v : ℝ) (ι : Type*) [Fintype ι] where
  S : ι → E →ₗ[ℝ] E
  a : ι → E
  b : E
  y : E
  c : ι → ℝ
  ht : 0 ≤ t
  hL : 0 ≤ L
  hv : 0 ≤ v
  kill : ∀ x ∈ K, ∀ i, S i x = 0
  stable : ∀ x : E, ∀ u : ℝ, 0 ≤ u → (∀ i, ‖S i x‖ ≤ u) → ‖Kᗮ.starProjection x‖ ≤ L * u
  approx : ∀ x : E, ‖x‖ ≤ 1 → ‖Jᗮ.starProjection x - ∑ i, c i • S i x‖ ≤ v
  small : ∀ i, ∀ x ∈ J, ‖x‖ ≤ 1 → |test (S i) (a i) b y x| ≤ t ^ 2 / 2

theorem eventual_kernel (J : Submodule ℝ E) (K : ℕ → Submodule ℝ E)
    (t L v sep : ℕ → ℝ) (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (windows : ∀ᶠ n in atTop, Nonempty (Window J (K n) (t n) (L n) (v n) (ι n)))
    (small : Tendsto (fun n => L n * t n + v n) atTop (𝓝 0))
    (apart : ∀ᶠ n in atTop, K n ≠ K (n+1) →
      sep n ≤ dist (K n).starProjection (K (n+1)).starProjection)
    (saving : ∀ᶠ n in atTop, L n * t n + v n + (L (n+1) * t (n+1) + v (n+1)) < sep n) :
    ∀ᶠ n in atTop, K n = J := by
  have near : ∀ᶠ n in atTop,
      dist J.starProjection (K n).starProjection ≤ L n * t n + v n := by
    filter_upwards [windows] with n h
    obtain ⟨w⟩ := h
    exact stack J (K n) w.S w.a w.b w.y w.c w.ht w.hL w.hv
      w.kill w.stable w.approx w.small
  have h := separated_limit J.starProjection (fun n => (K n).starProjection)
    _ sep small near (by
      filter_upwards [apart] with n h
      exact fun e => h (fun eq => e (by rw [eq]))) saving
  exact h.mono fun _ he => same_space he

end Rigid

end CommonInput
