import TiedEnvelope

/-! The full finite minimum, with positive drift removed rather than postulated
to be inactive. The centering error can depend on the sample and the form. -/

noncomputable section
open MeasureTheory Filter Topology Set
open FlagRecovery.Barrier.Passage
namespace Critical.Ties

variable {Ω E V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup V] [Module ℝ V]

/-- A strictly positive slope dominates the scalar fluctuations. -/
theorem inactive {A : ℕ → E →ₗ[ℝ] ℝ} {z : E} {u : ℕ → ℝ} {d : ℝ}
    (pos : 0 < d) (neg : Peak (fun n => A n (-z)) ‖-z‖)
    (err : Tendsto (fun n => u n - ((n:ℝ) / iteratedScale n * d + A n z)) atTop (𝓝 0)) :
    Tendsto u atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have late := inv_scale_atTop.eventually_ge_atTop ((b + ‖z‖ + 2) / d)
  filter_upwards [late, (neg 1 one_pos).1, err.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))]
    with n hn small low
  have high := (div_le_iff₀ pos).mp hn
  simp only [map_neg, norm_neg] at small
  change -1 < u n - ((n:ℝ) / iteratedScale n * d + A n z) at low
  linarith

/-- From centering every scalar cost to following the active face. -/
theorem active_selection {I : Type*} {s : Set I} (fin : s.Finite)
    {drift : I → ℝ} (nn : ∀ i ∈ s, 0 ≤ drift i)
    (zero : ∃ i ∈ s, drift i = 0)
    {A : ℕ → E →ₗ[ℝ] ℝ} {L : I → E} {u : I → ℕ → ℝ} {g : ℕ → ℝ}
    (law : ∀ i ∈ s, Peak (fun n => A n (L i)) ‖L i‖ ∧
                     Peak (fun n => A n (-(L i))) ‖-(L i)‖)
    (err : ∀ i ∈ s, Tendsto (fun n => u i n -
         ((n : ℝ) / iteratedScale n * drift i + A n (L i))) atTop (𝓝 0))
    (attain : ∀ᶠ n in atTop, IsLeast ((fun i => u i n) '' s) (g n)) :
    Tracks (L '' {i ∈ s | drift i = 0}) A g := by
  intro ε he
  obtain ⟨j,hj,ej⟩ := zero
  have near : ∀ᶠ n in atTop, ∀ i ∈ s, drift i = 0 →
      |u i n - A n (L i)| < ε := by
    apply fin.eventually_all.mpr
    intro i hi
    by_cases h : drift i = 0
    · have ti := err i hi
      simp only [h,mul_zero,zero_add] at ti
      exact (ti.eventually (Metric.ball_mem_nhds _ he)).mono fun n hn _ => by
        simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hn
    · exact Eventually.of_forall fun _ eq => (h eq).elim
  have away : ∀ᶠ n in atTop, ∀ i ∈ s, drift i ≠ 0 →
      ‖L j‖ + ε + 1 ≤ u i n := by
    apply fin.eventually_all.mpr
    intro i hi
    by_cases h : drift i = 0
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    · have hd := (nn i hi).lt_of_ne (Ne.symm h)
      exact ((inactive hd (law i hi).2 (err i hi)).eventually_ge_atTop _).mono fun _ hn _ => hn
  filter_upwards [attain,near,away,((law j hj).1 1 one_pos).1] with n h a b c
  constructor
  · rintro _ ⟨i,⟨hi,e⟩,rfl⟩
    have ub : g n ≤ u i n := h.2 ⟨i,hi,rfl⟩
    linarith [(abs_lt.mp (a i hi e)).2]
  · obtain ⟨i,hi,eq⟩ := h.1
    have ub : g n ≤ u j n := h.2 ⟨j,hj,rfl⟩
    have ei : drift i = 0 := by
      by_contra ne
      have lower := b i hi ne
      change u i n = g n at eq
      linarith [(abs_lt.mp (a j hj ej)).2]
    refine ⟨L i,⟨i,⟨hi,ei⟩,rfl⟩,?_⟩
    change u i n = g n at eq
    linarith [(abs_lt.mp (a i hi ei)).1]

/-- A convex combination of active costs is active. -/
theorem face_eq {s : Set V} {f : V →ₗ[ℝ] ℝ} {v : V} {b : ℝ}
    (h : v ∈ convexHull ℝ {x ∈ s | f x = b}) : f v = b := by
  exact le_antisymm
    (convexHull_min (t := {x | f x ≤ b}) (fun _ hx => hx.2.le)
      (convex_halfSpace_le f.isLinear _) h)
    (convexHull_min (t := {x | b ≤ f x}) (fun _ hx => hx.2.ge)
      (convex_halfSpace_ge f.isLinear _) h)

/-- In the flag case, every cost kills scalar shifts. If a combination of the
centered fluctuations vanishes, trace rigidity makes its deterministic price
zero, contradicting positive entropy. -/
theorem flag_nonzero {s : Set V} (f traceTest : V →ₗ[ℝ] ℝ) {b : ℝ} (hb : 0 < b)
    (L : V →ᵃ[ℝ] E) (tr : V) (trace_ne : traceTest tr ≠ 0)
    (root : ∀ x ∈ s, traceTest x = 0)
    (rigid : ∀ x : V, L x = 0 → ∃ t : ℝ, x = t • tr) :
    0 ∉ convexHull ℝ (L '' {x ∈ s | f x = b}) := by
  rw [← L.image_convexHull]
  rintro ⟨x,hx,e⟩
  have paid := face_eq hx
  have neutral : traceTest x = 0 := by
    apply face_eq (s := {x ∈ s | f x = b})
    apply convexHull_mono _ hx
    exact fun z hz => ⟨hz,root z hz.1⟩
  obtain ⟨t,ht⟩ := rigid x e
  rw [ht,map_smul,smul_eq_mul] at neutral
  have et := (mul_eq_zero.mp neutral).resolve_right trace_ne
  rw [ht,et,zero_smul,map_zero] at paid
  exact hb.ne paid

end Critical.Ties
