import JetPolynomial
import JetReading

/-!
The fixed rational example. The only external parameter of the main
theorem is the general critical case of the BKK linear projection
theorem stated in ProjectionBridge.
-/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre Tree Critical.Fine Projection

variable {K : Set Point} {a p : ℝ}

theorem polynomial_windows (k : Attractor K) (N : ℕ) (pa : 0 < a) (au : a < 1) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
      ∀ P : Polynomial3, P.totalDegree ≤ N → (∃ x y, value P x ≠ value P y) →
        Quantitative K (value P) a c M β := by
  obtain ⟨c,M,β,pc,pm,pb,all⟩ := uniform_quantitative k
    (Nat.zero_lt_succ N) (le_refl (0:ℝ)) pa au
  refine ⟨c,M,β,pc,pm,pb,?_⟩
  intro P d nc
  exact all _ (bounded_degree d).smooth (polynomial_controlled (d.trans (Nat.le_succ _)) nc)

theorem polynomial_readings (k : Attractor K) (bias : Centered p)
    (lin : LinearInput (source k bias.1)) (N : ℕ) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
      ∀ P : Polynomial3, P.totalDegree ≤ N → (∃ x y, value P x ≠ value P y) →
        ReadingLaw K (source k bias.1) c M β (value P) := by
  obtain ⟨c,M,β,pc,pm,pb,all⟩ := critical_controlled k bias lin
    (Nat.zero_lt_succ N) (le_refl (0:ℝ))
  refine ⟨c,M,β,pc,pm,pb,?_⟩
  intro P d nc
  exact all _ (bounded_degree d).smooth (polynomial_controlled (d.trans (Nat.le_succ _)) nc)

def AllReadings (K : Set Point) (μ : Measure Point) :=
  (∀ g : Point → ℝ, AnalyticReading K g →
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧ ReadingLaw K μ c M β g) ∧
  (∀ g : Point → ℝ, ContDiff ℝ ∞ g → (∀ x ∈ K, NonflatAt g x) →
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧ ReadingLaw K μ c M β g) ∧
  (∀ N : ℕ, ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
    ∀ P : Polynomial3, P.totalDegree ≤ N → (∃ x y, value P x ≠ value P y) →
      ReadingLaw K μ c M β (value P)) ∧
  ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
    (∀ g : Point → ℝ, Rep g → (∃ x y, g x ≠ g y) → ReadingLaw K μ c M β g) ∧
    ∀ z : Point, ReadingLaw K μ c M β (distance z)

theorem fixed_system (external : ExternalAtCriticality) :
    ∃ (K : Set Point) (k : Attractor K) (p : ℝ) (a : Range p),
      (∀ Y : Set Point, Attractor Y → Y = K) ∧
      Disjoint (left '' K) (right '' K) ∧
      (20764864052/10^11 < p ∧ p < 20764864061/10^11) ∧
      (∀ q : ℝ, CriticalRate q ↔ q = p) ∧
      (∀ q : ℝ, PathCritical K k q ↔ q = p) ∧
      IsProbabilityMeasure (source k a) ∧ EqualRates K (source k a) p ∧
      Inputs matrices Projection.offset (code k) p a.1 a.lt ∧
      Waiting K (source k a) p ∧
      (MeasurableSet (carrier K p) ∧ carrier K p ⊆ K ∧
        source k a (carrier K p)ᶜ = 0 ∧ μH[1] (carrier K p) = 0) ∧
      Simultaneous K p (source k a) ∧ AllReadings K (source k a) := by
  obtain ⟨K,k,p,a,uniq,sep,br,crit,path,prob,rates,bkk,wait,car,sing,centres⟩ :=
    critical_readings external
  have bias := critical_iff.mp ((crit p).mpr rfl)
  have lin := linear_projections external k a rates
  exact ⟨K,k,p,a,uniq,sep,br,crit,path,prob,rates,bkk,wait,car,sing,
    fun _ h => analytic_reading k bias lin h,
    fun _ d nf => smooth_reading k bias lin d nf,polynomial_readings k bias lin,centres⟩

end Critical.Cantor.Jets
end
