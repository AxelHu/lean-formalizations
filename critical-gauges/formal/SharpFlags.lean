import SharpWindows

/-!
## From diagonal martingale comparisons to an arbitrary finite flag

A factor is recorded by its growth rate and by the associated vector of
one-step martingale differences. We propagate a one-sided O(1) comparison
at the initial endpoint and a uniform upper comparison on straight paths.
-/

noncomputable section
open Filter Topology InnerProductSpace
namespace FlagRecovery.Barrier.Passage.Sharp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ℕ → E} {r : ℕ → ℕ} {v : E}

/-- The same error controls the linearized sums in every subinterval.
This uses the straight path in the Hilbert space and Cauchy-Schwarz. -/
theorem straight_interval (hr : Tendsto r atTop atTop)
    (mesh : Mesh S r (fun t => t • v)) (z : E) (a : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i m : ℕ, i + m ≤ r k →
      m * a + ⟪S (i+m) - S i,z⟫_ℝ ≤
        m * slope a ⟪v,z⟫_ℝ (r k) + ε * iteratedScale (r k) := by
  let δ := ε / (2 * (‖z‖ + 1))
  have hd : 0 < δ := by unfold δ; positivity
  have sz : 2 * δ * ‖z‖ ≤ ε := by
    have eq : δ * (2 * (‖z‖ + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [mesh δ hd, hr.eventually scale_pos] with k bound pos
  have linear (i : ℕ) (h : i ≤ r k) :
      |⟪S i,z⟫_ℝ - (i / (r k : ℝ)) * ⟪v,z⟫_ℝ * iteratedScale (r k)| ≤
      δ * ‖z‖ * iteratedScale (r k) := by
    have b := (abs_real_inner_le_norm
      (scaled S (r k) i - (i / (r k : ℝ)) • v) z).trans
        (mul_le_mul_of_nonneg_right (bound i h) (norm_nonneg _))
    rw [inner_sub_left, scaled, real_inner_smul_left, real_inner_smul_left] at b
    calc
      _ = |((iteratedScale (r k))⁻¹ * ⟪S i,z⟫_ℝ -
        (i / (r k : ℝ)) * ⟪v,z⟫_ℝ) * iteratedScale (r k)| := by
          congr 1
          rw [sub_mul, mul_comm (iteratedScale (r k))⁻¹, mul_assoc ⟪S i,z⟫_ℝ, inv_mul_cancel₀ pos.ne', mul_one]
      _ ≤ _ := by rw [abs_mul, abs_of_pos pos]; exact mul_le_mul_of_nonneg_right b pos.le
  intro i m him
  have x := (abs_le.mp (linear i (by omega))).1
  have y := (abs_le.mp (linear (i+m) him)).2
  rw [Nat.cast_add] at y
  rw [inner_sub_left, slope]
  simp only [div_eq_mul_inv] at x y ⊢
  linarith only [x, y, mul_le_mul_of_nonneg_right sz pos.le]

variable {V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℕ → V →L[ℝ] V} {R : ℕ → X →L[ℝ] X} {Q : ℕ → Y →L[ℝ] Y}
    {P U : Set (ℝ × E)}

/-- A diagonal block compared with its centered additive process.
Only one side of the uniform approximation is needed. -/
structure Diagonal (S : ℕ → E) (T : ℕ → V →L[ℝ] V) (a : ℝ) (z : E) : Prop where
  injective : ∀ i, Function.Injective (T i)
  lower : ∃ C : ℝ, ∀ n : ℕ, n * a + ⟪S n,z⟫_ℝ ≤ cost T 0 n + C
  upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i m : ℕ, i + m ≤ n →
    cost T i m ≤ m * a + ⟪S (i+m) - S i,z⟫_ℝ + ε * iteratedScale n

/-- The inductive estimates valid at each node of the flag. -/
structure Bounds (S : ℕ → E) (T : ℕ → V →L[ℝ] V) (P : Set (ℝ × E)) : Prop where
  injective : ∀ i, Function.Injective (T i)
  finite : P.Finite
  nonempty : P.Nonempty
  lower : ∀ p ∈ P, ∃ C : ℝ, ∀ n : ℕ, n * p.1 + ⟪S n,p.2⟫_ℝ ≤ cost T 0 n + C
  upper : ∀ (v : E) (r : ℕ → ℕ), Tendsto r atTop atTop →
    Mesh S r (fun t => t • v) → ∀ a d : ℝ,
    (∀ p ∈ P, p.1 ≤ a ∧ (p.1 = a → ⟪v,p.2⟫_ℝ ≤ d)) → Fits T r a d

theorem Diagonal.bounds {a : ℝ} {z : E} (h : Diagonal S T a z) :
    Bounds S T {(a,z)} where
  injective := h.injective
  finite := Set.finite_singleton _
  nonempty := Set.singleton_nonempty _
  lower p hp := by rw [Set.mem_singleton_iff.mp hp]; exact h.lower
  upper v r hr mesh b d test := by
    obtain ⟨le,tie⟩ := test (a,z) (Set.mem_singleton _)
    refine Fits.relax ?_ hr le tie
    intro ε he
    filter_upwards [straight_interval hr mesh z a _ (half_pos he),
      hr.eventually (h.upper _ (half_pos he))] with k lim cmp
    intro i m hm
    linarith only [lim i m hm, cmp i m hm]

variable [Nontrivial V] [Nontrivial X] [Nontrivial Y]

theorem lift_cost (inj : ∀ i, Function.Injective (T i))
    (ri : ∀ i, Function.Injective (R i)) {C : ℝ} (hc : 1 ≤ C)
    (cmp : ∀ w, ‖prodOp R w‖ ≤ C * ‖prodOp T w‖) (n : ℕ) :
    cost R 0 n ≤ cost T 0 n + Real.log C := by
  have z := Real.log_le_log
    (norm_pos_iff.mpr (inj_nonzero (prod_inj ri _))) (cmp (List.range' 0 n))
  rw [Real.log_mul (zero_lt_one.trans_le hc).ne'
    (norm_pos_iff.mpr (inj_nonzero (prod_inj inj _))).ne', add_comm] at z
  exact z

theorem Bounds.join (e : Extension T R Q)
    (inj : ∀ i, Function.Injective (T i)) (env : Envelope T)
    (l : Bounds S R P) (q : Bounds S Q U) :
    Bounds S T (P ∪ U) where
  injective := inj
  finite := l.finite.union q.finite
  nonempty := l.nonempty.mono Set.subset_union_left
  lower p hp := by
    obtain ⟨C,hc,cmp⟩ := e.compare_norms
    rcases hp with a | b
    · obtain ⟨D,hd⟩ := l.lower p a
      refine ⟨Real.log C + D, fun n => ?_⟩
      exact (hd n).trans (by
        rw [← add_assoc]
        exact add_le_add (lift_cost inj l.injective hc (fun w => (cmp w).1) n) le_rfl)
    · obtain ⟨D,hd⟩ := q.lower p b
      refine ⟨Real.log C + D, fun n => ?_⟩
      exact (hd n).trans (by
        rw [← add_assoc]
        exact add_le_add (lift_cost inj q.injective hc (fun w => (cmp w).2) n) le_rfl)
  upper v r hr mesh a d test :=
    Fits.join e inj l.injective q.injective hr env
      (l.upper v r hr mesh a d (fun p hp => test p (.inl hp)))
      (q.upper v r hr mesh a d (fun p hp => test p (.inr hp)))

end FlagRecovery.Barrier.Passage.Sharp
end
