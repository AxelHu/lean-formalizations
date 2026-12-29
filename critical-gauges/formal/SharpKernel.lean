import CriticalCosts
import FiniteCriterion

/-!
## The path part of the sharp lower limit

The Strassen ball is specified by the energy of finite partitions. Its
two-interval estimate gives a quantitative rigidity bound. A path reaching
the sphere at its terminal time has no energy left for deviations from a line.
-/

noncomputable section
open Filter Topology InnerProductSpace Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit energy ball on [0,1], expressed without time derivatives.
Values outside [0,1] are ignored. -/
def Energy (f : ℝ → E) : Prop :=
  f 0 = 0 ∧ ∀ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 → t n = 1 →
    (∀ i < n, t i < t (i+1)) →
    ∑ i ∈ range n, ‖f (t (i+1)) - f (t i)‖ ^ 2 / (t (i+1) - t i) ≤ 1

theorem line_energy {v : E} (hv : ‖v‖ ≤ 1) : Energy (fun t => t • v) := by
  refine ⟨zero_smul _ _, ?_⟩
  intro n t ht hu inc
  calc
    _ = ∑ i ∈ range n, (t (i+1) - t i) * ‖v‖ ^ 2 := by
      refine sum_congr rfl fun i hi => ?_
      have pos := sub_pos.mpr (inc i (mem_range.mp hi))
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_pos pos]
      field_simp
    _ = ‖v‖ ^ 2 := by rw [← sum_mul, sum_range_sub t n, hu, ht, sub_zero, one_mul]
    _ ≤ 1 := by nlinarith [norm_nonneg v]

variable {f : ℝ → E}

omit [InnerProductSpace ℝ E] in
theorem Energy.endpoint (h : Energy f) : ‖f 1‖ ≤ 1 := by
  have h₁ := h.2 1 (fun i => i) (by simp) (by simp) (by simp)
  simp [h.1] at h₁
  nlinarith

theorem Energy.deficit (h : Energy f) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    ‖f t - t • f 1‖ ^ 2 ≤ t * (1-t) * (1 - ‖f 1‖ ^ 2) := by
  let p : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 1 then t else 1
  have inc : ∀ i < 2, p i < p (i+1) := by
    intro i hi
    have d : i = 0 ∨ i = 1 := by omega
    rcases d with rfl | rfl <;> simp [p, ht, hu]
  have h₂ := h.2 2 p (by simp [p]) (by simp [p]) inc
  simp [sum_range_succ, p, h.1] at h₂
  have hu' : 0 < 1 - t := sub_pos.mpr hu
  have z := mul_le_mul_of_nonneg_left h₂ (mul_pos ht hu').le
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  rw [norm_sub_sq_real, real_inner_comm (f t)] at z
  field_simp at z
  linarith

theorem Energy.rigid (h : Energy f) (sat : ‖f 1‖ = 1) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    f t = t • f 1 := by
  rcases ht.1.eq_or_lt with e | pos
  · rw [← e, h.1, zero_smul]
  rcases ht.2.eq_or_lt with e | lt
  · rw [e, one_smul]
  have b := h.deficit pos lt
  rw [sat, one_pow, sub_self, mul_zero] at b
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

/-- Vector-valued partial sums, normalized using the paper's L(n). -/
def scaled (S : ℕ → E) (n m : ℕ) := (iteratedScale n)⁻¹ • S m

/-- Uniform convergence on the discrete time mesh. -/
def Mesh (S : ℕ → E) (r : ℕ → ℕ) (f : ℝ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ m ≤ r k,
    ‖scaled S (r k) m - f (m / (r k : ℝ))‖ ≤ ε

/-- Pathwise form of the external functional iterated-logarithm law.
Only the mesh points of the piecewise linear interpolation are used. -/
structure Strassen (S : ℕ → E) : Prop where
  compact : ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ ∃ f, Energy f ∧ Mesh S (r ∘ s) f
  attain : ∀ f, Energy f → ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ Mesh S r f

variable {S : ℕ → E} {r : ℕ → ℕ}

theorem Mesh.endpoint (h : Mesh S r f) (hr : Tendsto r atTop atTop) :
    Tendsto (fun k => scaled S (r k) (r k)) atTop (𝓝 (f 1)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (ε/2) (half_pos hε), hr.eventually (eventually_gt_atTop 0)]
    with k hk pos
  have d := hk (r k) le_rfl
  rw [div_self (by positivity : (r k : ℝ) ≠ 0)] at d
  rw [dist_eq_norm]
  exact d.trans_lt (half_lt_self hε)

theorem Strassen.bound (h : Strassen S) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ‖scaled S n n‖ ≤ 1 + ε := by
  by_contra bad
  obtain ⟨r, hr, large⟩ := frequently_iff_seq_forall.mp (not_eventually.mp bad)
  obtain ⟨s, hs, f, hf, lim⟩ := h.compact r hr
  have b := (lim.endpoint (hr.comp hs)).norm
  obtain ⟨k, hk⟩ := (b.eventually_lt_const (hf.endpoint.trans_lt (lt_add_of_pos_right 1 he))).exists
  exact large (s k) hk.le

theorem Strassen.line (h : Strassen S) {v : E} (hv : ‖v‖ ≤ 1) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ Mesh S r (fun t => t • v) :=
  h.attain _ (line_energy hv)

/-- Any sequence attaining a unit functional is uniformly straight. The
statement is simultaneous in all directions because the error is measured
in the Hilbert norm. -/
theorem Strassen.rigid (h : Strassen S) (hr : Tendsto r atTop atTop)
    {v : E} (hv : ‖v‖ = 1)
    (sat : Tendsto (fun k => ⟪scaled S (r k) (r k), v⟫_ℝ) atTop (𝓝 1)) :
    Mesh S r (fun t => t • v) := by
  intro ε he
  by_contra bad
  obtain ⟨u, hu, fail⟩ := frequently_iff_seq_forall.mp (not_eventually.mp bad)
  obtain ⟨s, hs, f, hf, lim⟩ := h.compact (r ∘ u) (hr.comp hu)
  have times := (hr.comp hu).comp hs
  have z := tendsto_nhds_unique
    ((lim.endpoint times).inner tendsto_const_nhds) (sat.comp (hu.comp hs))
  have eq : f 1 = v := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have d := hf.endpoint
    have a := norm_sub_sq_real (f 1) v
    rw [hv, z] at a
    nlinarith [norm_nonneg (f 1)]
  have norm : ‖f 1‖ = 1 := eq ▸ hv
  obtain ⟨k, good, pos⟩ := ((lim ε he).and
    (times.eventually (eventually_gt_atTop 0))).exists
  apply fail (s k)
  intro m hm
  have ht : (m:ℝ) / (((r ∘ u) ∘ s) k : ℝ) ∈ Set.Icc 0 1 := by
    refine ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < (((r ∘ u) ∘ s) k : ℝ))).mpr ?_⟩
    exact_mod_cast hm
  have g := good m hm
  rw [hf.rigid norm ht, eq] at g
  exact g

end FlagRecovery.Barrier.Passage.Sharp
end
