import Readings.Sampling

/-! # Ball comparisons including all grid boundaries -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Readings
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe
open scoped Matrix.Norms.Operator

section Tiles

variable {k : ℕ} {r : ℝ} {x y : Fin k → ℝ}

abbrev BoxId (k : ℕ) := Fin k → ℤ

def tile (r : ℝ) (x : Fin k → ℝ) : BoxId k := fun i ↦ ⌊x i / r⌋

def shiftBox (j : Fin k → Fin 3) (b : BoxId k) : BoxId k :=
  fun i ↦ b i + (j i).val - 1

lemma shift_injective (j : Fin k → Fin 3) : Function.Injective (shiftBox j) := by
  intro b c h
  funext i
  have hi := congrFun h i
  simp only [shiftBox] at hi
  omega

lemma tile_m (k : ℕ) (r : ℝ) : Measurable (tile (k := k) r) := by
  refine measurable_pi_lambda _ fun i ↦ ?_
  have hv : Measurable (fun x : Fin k → ℝ ↦ x i / r) := by fun_prop
  exact (Int.floor_mono (R := ℝ)).measurable.comp hv

lemma nearby (hr : 0 < r) (h : tile r y = tile r x) : dist y x < r := by
  rw [dist_pi_lt_iff hr]
  intro i
  have hi : ⌊y i / r⌋ = ⌊x i / r⌋ := congrFun h i
  have h₁ := Int.floor_le (y i / r)
  have h₂ := Int.lt_floor_add_one (y i / r)
  rw [hi] at h₁ h₂
  have h₃ := Int.floor_le (x i / r)
  have h₄ := Int.lt_floor_add_one (x i / r)
  rw [Real.dist_eq,← div_lt_one hr,← abs_of_pos hr,← abs_div,sub_div,abs_lt]
  constructor <;> linarith

lemma covers (hr : 0 < r) (h : dist y x < r) :
    ∃ j : Fin k → Fin 3, tile r y = shiftBox j (tile r x) := by
  rw [dist_pi_lt_iff hr] at h
  have he (i : Fin k) : ∃ j : Fin 3, ⌊y i / r⌋ = ⌊x i / r⌋ + j.val - 1 := by
    have hu : |y i / r - x i / r| < 1 := by
      rw [← sub_div,abs_div,abs_of_pos hr,div_lt_one hr,← Real.dist_eq]
      exact h i
    rw [abs_lt] at hu
    have h₁ := Int.floor_mono (show x i / r - 1 ≤ y i / r by linarith)
    have h₂ := Int.floor_mono (show y i / r ≤ x i / r + 1 by linarith)
    rw [Int.floor_sub_one] at h₁
    rw [Int.floor_add_one] at h₂
    refine ⟨⟨(⌊y i / r⌋ - ⌊x i / r⌋ + 1).toNat,by omega⟩,?_⟩
    change _ = ⌊x i / r⌋ + ((⌊y i / r⌋ - ⌊x i / r⌋ + 1).toNat : ℤ) - 1
    omega
  choose j hj using he
  exact ⟨j,funext hj⟩

end Tiles

section NearbyMass

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Fin k → ℝ} {r : ℝ}

/-- Mass in the surrounding grid of closed neighbours. -/
def vicinity (μ : Measure Ω) (f : Ω → Fin k → ℝ) (r : ℝ) (b : BoxId k) :=
  ∑' j, price μ (tile r ∘ f) univ (shiftBox j b)

lemma budget (μ : Measure Ω) (hf : Measurable f) (r : ℝ) :
    ∑' b, vicinity μ f r b ≤ (Fintype.card (Fin k → Fin 3) : ℝ≥0∞) * μ univ := by
  have hc (b : BoxId k) : MeasurableSet {x | (tile r ∘ f) x = b} :=
    measurableSet_eq_fun ((tile_m k r).comp hf) measurable_const
  unfold vicinity
  rw [ENNReal.tsum_comm]
  have hh (j : Fin k → Fin 3) := ENNReal.tsum_comp_le_tsum_of_injective
    (shift_injective j) (price μ (tile r ∘ f) univ)
  refine (ENNReal.tsum_le_tsum hh).trans ?_
  rw [total hc MeasurableSet.univ,tsum_fintype]
  simp

lemma near_mass (μ : Measure Ω) (f : Ω → Fin k → ℝ) (hr : 0 < r) (x : Ω) :
    μ (f ⁻¹' ball (f x) r) ≤ vicinity μ f r (tile r (f x)) := by
  unfold vicinity price
  refine (measure_mono ?_).trans (measure_iUnion_le _)
  intro y hy
  obtain ⟨j,hj⟩ := covers hr (show dist (f y) (f x) < r from hy)
  exact mem_iUnion.mpr ⟨j,mem_univ _,hj⟩

lemma inner_mass (μ : Measure Ω) (f : Ω → Fin k → ℝ) (hr : 0 < r) (x : Ω) :
    price μ (tile r ∘ f) univ (tile r (f x)) ≤ μ (f ⁻¹' ball (f x) r) :=
  measure_mono fun y hy ↦ nearby hr (show tile r (f y) = tile r (f x) from hy.2)

end NearbyMass

section Reports

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Fin k → ℝ} {r : ℝ}

/-- Prices may use the whole original law, whereas the final law is
restricted. All that enters is domination on retained cells. -/
structure Report (μ : Measure Ω) (f : Ω → Fin k → ℝ) (r : ℕ → ℝ) where
  keep : ℕ → Set Ω
  weight : ℕ → BoxId k → ℝ≥0∞
  bound : ℝ≥0∞
  finite : bound ≠ ∞
  budget : ∀ n, ∑' b, weight n b ≤ bound
  pay : ∀ n b, price μ (tile (r n) ∘ f) (keep n) b ≤ weight n b

variable {radii : ℕ → ℝ} [IsFiniteMeasure μ]

def Report.seen (T : Report μ f radii) (n : ℕ) (x : Ω) :=
  T.weight n (tile (radii n) (f x))

/-- Almost surely, the sampled score and the ball probability have the
same exponent at every sufficiently late retained time. -/
theorem Report.compare (T : Report μ f radii) (hf : Measurable f)
    (hr : ∀ n, 0 < radii n) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ T.keep n →
      amount s n * T.seen n x ≤ (μ.map f) (ball (f x) (radii n)) ∧
      amount s n * (μ.map f) (ball (f x) (radii n)) ≤ T.seen n x := by
  let c n := tile (radii n) ∘ f
  have h₁ := uniform μ c (fun _ ↦ univ) T.weight T.finite T.budget hs
  have h₂ := uniform μ c T.keep (fun n ↦ vicinity μ f (radii n))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ univ))
    (fun n ↦ Readings.budget μ hf (radii n)) hs
  filter_upwards [h₁,h₂] with x hx hy
  filter_upwards [hx,hy] with n hn hm
  intro h
  rw [Measure.map_apply hf measurableSet_ball]
  exact ⟨(hn (mem_univ x)).trans (inner_mass μ f (hr n) x),
    (mul_le_mul_right (near_mass μ f (hr n) x) _).trans ((hm h).trans (T.pay _ _))⟩

end Reports

end Readings
end
