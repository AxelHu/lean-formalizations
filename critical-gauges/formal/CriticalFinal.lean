import NullImages
import WidthConcentration
import CriticalDigits

/-! End-to-end statement for the fixed rational pair. The dimension and
the optimal gauge are separate questions and are not asserted here. -/

noncomputable section
namespace Critical.Cantor.Walk
open Real MeasureTheory Tree Metric Quad

def Waiting (K : Set Point) (μ : Measure Point) (p : ℝ) :=
  ∀ H : ℝ, 0 < H →
    (∑' a : Passage p H, ediam (cyl K a.val)) ≤ budget H ∧
    ∀ n : ℕ, 0 < n →
      (1/8 : ℝ)^12 / 84 * min (H+1) (√(n:ℝ)) ≤ √(n:ℝ)*μ.real (reached K p H n)ᶜ ∧
      √(n:ℝ)*μ.real (reached K p H n)ᶜ ≤ 2163 * min (H+1) (√(n:ℝ))

def Simultaneous (K : Set Point) (p : ℝ) (μ : Measure Point) :=
  (∀ g : Point → ℝ, ∀ L : NNReal, LipschitzOnWith L g K →
    AEMeasurable g μ ∧ volume (g '' carrier K p) = 0 ∧ (μ.map g).MutuallySingular volume) ∧
  (∀ g : Point → ℝ, (∀ x ∈ K, ContDiffAt ℝ 1 g x) → (μ.map g).MutuallySingular volume) ∧
  (∀ g : Point → ℝ, (∀ x ∈ K, AnalyticAt ℝ g x) → (μ.map g).MutuallySingular volume) ∧
  (∀ g : Point → ℝ, Rep g → (μ.map g).MutuallySingular volume) ∧
   ∀ z : Point, (μ.map (distance z)).MutuallySingular volume

variable {K : Set Point} {p : ℝ}

theorem waiting_estimates (k : Attractor K) (c : Centered p) :
    Waiting K (source k c.1) p := by
  intro H ph
  refine ⟨sum_diameters k c.1 H,?_⟩
  intro n pn
  rw [unhit k c.1]
  exact c.two_sided ph pn

theorem all_images (k : Attractor K) (c : Centered p) :
    Simultaneous K p (source k c.1) :=
  ⟨fun _ _ lip => ⟨image_measurable k c lip,null_image k c.1 lip,singular_image k c lip⟩,
    fun _ a => smooth_image k c a,fun _ a => analytic_image k c a,explicit_images k c⟩

theorem at_bias (k : Attractor K) (c : Centered p) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ Observations K (source k c.1) C β := by
  have a : (1:ℝ)/8 ≤ p := c.bracket.1
  have b : (1:ℝ)/8 ≤ 1-p := by linarith only [c.1.2]
  obtain ⟨C,β,pc,pb,pass,_⟩ := uniform_observations k (by norm_num : (0:ℝ) < 1/8)
    (by norm_num)
  refine ⟨C,β,pc,pb,pass _ (source_prob k c.1) ?_⟩
  exact bernoulli_balanced k _ _ a b

/-- All quantifiers concern the same invariant compact set, critical
Bernoulli parameter, measure and conull set. The threshold convention
is non-strict at first passage. -/
theorem singular_critical :
    ∃ (K : Set Point) (k : Attractor K) (p : ℝ) (a : Range p),
      (∀ Y : Set Point, Attractor Y → Y = K) ∧
      Disjoint (left '' K) (right '' K) ∧
      (20764864052/10^11 < p ∧ p < 20764864061/10^11) ∧
      (∀ q : ℝ, CriticalRate q ↔ q = p) ∧
      (∀ q : ℝ, PathCritical K k q ↔ q = p) ∧
      (∀ w, IsLeast (bounds w) (op w)) ∧
      IsProbabilityMeasure (source k a) ∧ EqualRates K (source k a) p ∧
      Waiting K (source k a) p ∧
      (MeasurableSet (carrier K p) ∧ carrier K p ⊆ K ∧
        source k a (carrier K p)ᶜ = 0 ∧ μH[1] (carrier K p) = 0) ∧
      Simultaneous K p (source k a) ∧
      (∃ c : ℝ, 0 < c ∧ (∀ g : Point → ℝ, Rep g → Intervals (g '' K) c) ∧
        ∀ z : Point, Intervals (distance z '' K) c) ∧
      ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ Observations K (source k a) C β := by
  obtain ⟨p,h,u⟩ := unique_rate
  have c := critical_iff.mp h
  have e (q : ℝ) : CriticalRate q ↔ q = p := ⟨u q,fun eq => by rwa [eq]⟩
  exact ⟨dust,attractor,p,c.1,unique,attractor.separation,digits h,e,
    fun q => (path_iff attractor).trans (e q),actual,source_prob _ c.1,
    almost_sure attractor c,waiting_estimates attractor c,common_carrier attractor c,
    all_images attractor c,all_scales attractor,at_bias attractor c⟩

end Critical.Cantor.Walk
