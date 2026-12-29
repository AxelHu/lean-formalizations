import PastTransfer

/-! Marked critical gauge theorem with the symbolic, probabilistic and
geometric interfaces separated. In contrast to the direct one-sided
variant, the scalar martingale LIL may be supplied on any extension. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
open FlagRecovery.Barrier.Passage
namespace Critical.Selected

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A] [Nonempty A]
    [Countable A] [StandardBorelSpace A] {p : Measure (M × A)} [IsProbabilityMeasure p]
    {E R W V : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace R] [TopologicalSpace R] [CompactSpace R] [FirstCountableTopology R]
    [MeasurableSpace W] {ν : Measure W} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ}

def criticalPrice (q : Fin d) (θ : ℝ) (u : Fin d → ℝ) :=
  level q θ * lastSide q u - excess u (lastSide q u)

theorem marked_gauge (b : M × A) (π : W → Paths M A) (law : MeasurePreserving π ν (marked p))
    {a : Fin d → ℝ} (pos : ∀ i, 0 < a i) {q : Fin d} {θ h : ℝ}
    (ht : θ ∈ Ioc (0:ℝ) 1) (paid : criticalPrice q θ a = h)
    {v : ℕ → Paths M A → Fin d → ℝ} {f : (ℕ → M) → (ℕ → A) → E}
    (data : ∀ n, ∃ u : (Fin n → M × A) → Fin d → ℝ,
      Measurable u ∧ v n = u ∘ pastOf n pack)
    (g : Geometry p R v f)
    (rate : ∀ i, ∀ᵐ y ∂marked p, Tendsto (fun n : ℕ => v n y i / n) atTop (𝓝 (a i)))
    (L : Equiv.Perm (Fin d) → V) (S : W → ℕ → V →ₗ[ℝ] ℝ)
    (miss : 0 ∉ convexHull ℝ (L '' {σ ∈ univ | pay q θ a σ = h}))
    (scalar : ∀ z : V, ∀ᵐ w ∂ν, Ties.Peak (fun n => S w n z / iteratedScale n) ‖z‖)
    (approx : ∀ σ, ∀ᵐ w ∂ν, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |pay q θ (v n (π w)) σ - observed p n (π w) - n * (pay q θ a σ - h) - S w n (L σ)| ≤ B) :
    ∃ z ∈ convexHull ℝ (L '' {σ ∈ univ | pay q θ a σ = h}), 0 < ‖z‖ ∧
      (∀ u ∈ convexHull ℝ (L '' {σ ∈ univ | pay q θ a σ = h}), ‖z‖ ≤ ‖u‖) ∧
      (∀ᵐ y ∂marked p, limsup (fun n => (criticalPrice q θ (v n y) -
        observed p n y) / iteratedScale n) atTop = ‖z‖) ∧
      ∀ c : ℝ, 0 < c → c * Real.sqrt ((lastSide q a) / Real.log 2) < ‖z‖ / Real.log 2 →
        ∀ᵐ m ∂stream p.fst, ∃ X : Set E, MeasurableSet X ∧
          ((infinitePi (fun i => p.condKernel (m i))).map (f m)) Xᶜ = 0 ∧
            Measure.mkMetric (binaryGauge (level q θ) c) X = 0 := by
  have mean : IsLeast (pay q θ a '' univ) h := by
    rw [← paid]
    exact dual_identity q ht a
  obtain ⟨z,hz,nz,best,both⟩ := Ties.tied_fluctuation finite_univ
    (fun w n => pay q θ (v n (π w))) (fun w n => observed p n (π w)) _ _ mean L S miss
    scalar (fun σ _ => approx σ)
  have eq (u : Fin d → ℝ) : Ties.price univ (pay q θ u) =
      criticalPrice q θ u := (dual_identity q ht u).csInf_eq
  simp only [eq] at both
  have tests := cut_statistics p data (level q θ) q
  let D := build_walk p b (fun n => (tests n).1) (fun n => (tests n).2) g
  let F (n : ℕ) (y : Paths M A) :=
    (criticalPrice q θ (v n y) - observed p n y) / iteratedScale n
  have mf (n : ℕ) : Measurable (F n) := by
    obtain ⟨u,mu,eu⟩ := (tests n).2
    have mg := mu.comp ((letters_meas n).comp (packed p).measurable)
    rw [show F n = (fun y => (u ∘ pastOf n pack) y / iteratedScale n) by
      rw [← eu]; rfl]
    exact mg.div_const _
  have peaks := descend_peak law mf (k := ‖z‖) (both.mono fun _ t => t.1)
  refine ⟨z,hz,nz,best,peaks.mono (fun _ t => t.limit),fun c hc room => ?_⟩
  have speed : ∀ᵐ y ∂marked p,
      Tendsto (fun n : ℕ => lastSide q (v n y) / n) atTop (𝓝 (lastSide q a)) := by
    filter_upwards [eventually_all.mpr rate] with y hy
    exact sorted_speed q (v := fun n => v n y) hy
  have pa : 0 < lastSide q a := pos _
  have log := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine translate_budget (level_pos q ht) (div_pos pa log) hc room ?_
  intro t pt win
  rw [mul_div_cancel₀ _ log.ne',mul_div_cancel₀ _ log.ne'] at win
  have cover := selected_limit (level_pos q ht) pt pa D speed peaks win
  rw [← (conditional_stream p).1]
  filter_upwards [cover,(conditional_stream p).2] with m hm hkernel
  rwa [← hkernel]

end Critical.Selected
