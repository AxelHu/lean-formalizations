import LocalOrders
import GraphMeasures

/-! ### GraphAddition -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace DimensionLift

/-!
Graph parameters may have unbounded slopes and may be dependent on
the base. Only domination by a product law is required.
-/

lemma Adds.change {f g h : ℝ → ℝ} {d : ℝ}
    (u : Adds f g d) (p : EquivalentMass g h) : Adds f h d := by
  constructor
  · intro t
    rw [u.1 t]
    exact ⟨fun q s hs ↦ p.below.mp (q s hs), fun q s hs ↦ p.below.mpr (q s hs)⟩
  · intro t
    rw [u.2 t]
    exact ⟨fun q s hs ↦ p.above.mp (q s hs), fun q s hs ↦ p.above.mpr (q s hs)⟩

variable {Z X A : Type*} [MetricSpace Z] [MetricSpace X]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace A]
    [BorelSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X]
    [MeasurableSpace.CountablyGenerated A]

theorem graph_addition {μ : Measure Z} {α : Measure A}
    [IsFiniteMeasure μ] [IsFiniteMeasure α] {κ : Kernel Z A} [IsFiniteKernel κ]
    (ac : μ ⊗ₘ κ ≪ μ.prod α)
    {π : X → Z} (proj : ∀ x y, dist (π x) (π y) ≤ dist x y)
    {g : Z × A → X} (m : Measurable g) (left : ∀ z a, π (g (z,a)) = z)
    {L : A → ℝ} (meas : Measurable L)
    (lip : ∀ a z y, dist (g (z,a)) (g (y,a)) ≤ L a * dist z y)
    {d : ℝ} (dim : ∀ᵐ z ∂μ, Exact (mass μ z) d) :
    ∀ᵐ p ∂μ ⊗ₘ κ,
      Adds (mass ((μ ⊗ₘ κ).map g) (g p))
        (mass ((κ p.1).map (atBase g p.1)) (g p)) d := by
  let s (n : ℕ) := {a | L a ≤ (n : ℝ)}
  have sm (n : ℕ) : MeasurableSet (s n) := measurableSet_le meas measurable_const
  have fibres : ∀ᵐ z ∂μ, κ z ≪ α := by
    have t : μ ⊗ₘ κ ≪ μ ⊗ₘ Kernel.const Z α := by
      rwa [Measure.compProd_const]
    exact t.kernel_of_compProd
  have lifted : ∀ᵐ p ∂μ ⊗ₘ κ, Exact (mass μ p.1) d :=
    ((Measure.quasiMeasurePreserving_fst (ν := α)).ae dim).filter_mono ac.ae_le
  have final (n : ℕ) : ∀ᵐ p ∂μ ⊗ₘ κ, p.2 ∈ s n →
      Adds (mass ((μ ⊗ₘ κ).map g) (g p))
        (mass ((κ p.1).map (atBase g p.1)) (g p)) d := by
    have t := ac.restrict (univ ×ˢ s n)
    rw [restrict_prod] at t
    have whole := on_piece (MeasurableSet.univ.prod (sm n)) t m
    have part : ∀ᵐ p ∂μ ⊗ₘ κ, p.2 ∈ s n →
        EquivalentMass (mass ((κ p.1).map (atBase g p.1)) (g p))
          (mass ((α.restrict (s n)).map (atBase g p.1)) (g p)) := by
      apply Measure.ae_compProd_of_ae_ae
      · simp only [imp_iff_not_or, setOf_or]
        exact ((sm n).preimage measurable_snd).compl.union
          (compare_event m κ (Kernel.const Z (α.restrict (s n))))
      · filter_upwards [fibres] with z hz
        exact on_piece (sm n) (hz.restrict (s n)) (atBase_m m z)
    filter_upwards [whole,part,lifted] with p h1 h2 hd
    intro hn
    have slope : ∀ b ∈ s n, ∀ z y, dist (g (z,b)) (g (y,b)) ≤ (n : ℝ) * dist z y :=
      fun b hb u v ↦ (lip b u v).trans (mul_le_mul_of_nonneg_right hb dist_nonneg)
    have eq := compare_balls μ α proj m left (Nat.cast_nonneg n) slope (left p.1 p.2)
    have cmp := (h1 ⟨mem_univ _, hn⟩).trans eq
    exact (addition cmp hd (mass_nn _ _) (mass_nn _ _)).change (h2 hn).symm
  filter_upwards [ae_all_iff.mpr final] with p hp
  obtain ⟨n,hn⟩ := exists_nat_ge (L p.2)
  exact hp n hn

end DimensionLift
end

/-! ### GraphFormula -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace DimensionLift

/-!
Measured Lipschitz sections, sampled on an arbitrary probability space.
Both local dimensions are evaluated using the logarithms of ball masses.
-/

def LogAddition (whole fibre : ℝ → ℝ) (d : ℝ) : Prop :=
  (∀ t, (∀ s < d+t, ∀ᶠ r in small, s < ratio whole r) ↔
    (∀ s < t, ∀ᶠ r in small, s < ratio fibre r)) ∧
  (∀ t, (∀ s > d+t, ∀ᶠ r in small, ratio whole r < s) ↔
    (∀ s > t, ∀ᶠ r in small, ratio fibre r < s))

theorem LogAddition.at_value {whole fibre : ℝ → ℝ} {d t : ℝ}
    (p : LogAddition whole fibre d) :
    Tendsto (ratio whole) small (𝓝 (d+t)) ↔ Tendsto (ratio fibre) small (𝓝 t) := by
  rw [tendsto_order,tendsto_order,p.1 t,p.2 t]

theorem Adds.to_logs {f g : ℝ → ℝ} {d : ℝ}
    (h : Adds f g d) (hf : ∀ᶠ r in small, 0 < f r)
    (hg : ∀ᶠ r in small, 0 < g r) : LogAddition f g d := by
  constructor
  · intro t
    rw [← lower_iff hf, ← lower_iff hg, h.1]
  · intro t
    rw [← upper_iff hf, ← upper_iff hg, h.2]

variable {Ω Z X A : Type*} [MeasurableSpace Ω]
    [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [HasBesicovitchCovering X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {P : Measure Ω} [IsFiniteMeasure P]

/-- The conditional law is the regular conditional distribution of the original
point given its projection. The graph need only represent the point almost surely. -/
theorem sample {z : Ω → Z} {w : Ω → A} {x : Ω → X}
    (mz : Measurable z) (mw : Measurable w) (mx : Measurable x)
    (ac : P.map (fun ω ↦ (z ω,w ω)) ≪ (P.map z).prod (P.map w))
    {π : X → Z} (proj : ∀ x y, dist (π x) (π y) ≤ dist x y)
    {g : Z × A → X} (m : Measurable g) (left : ∀ z a, π (g (z,a)) = z)
    {L : A → ℝ} (meas : Measurable L)
    (lip : ∀ a z y, dist (g (z,a)) (g (y,a)) ≤ L a * dist z y)
    (point : x =ᵐ[P] fun ω ↦ g (z ω,w ω))
    {d : ℝ} (dim : ∀ᵐ y ∂P.map z, Tendsto (ratio (mass (P.map z) y)) small (𝓝 d)) :
    ∀ᵐ ω ∂P, LogAddition (mass (P.map x) (x ω))
      (mass (condDistrib x z P (z ω)) (x ω)) d := by
  have base : ∀ᵐ y ∂P.map z, Exact (mass (P.map z) y) d := by
    filter_upwards [dim,on_support (P.map z)] with y hy hs
    exact (exact_iff (positive.mono hs)).mpr hy
  have law : P.map z ⊗ₘ condDistrib w z P = P.map (fun ω ↦ (z ω,w ω)) :=
    compProd_map_condDistrib mw.aemeasurable
  have h := graph_addition (law.symm ▸ ac : P.map z ⊗ₘ condDistrib w z P ≪
    (P.map z).prod (P.map w)) proj m left meas lip base
  rw [law,Measure.map_map m (mz.prodMk mw)] at h
  have hl : P.map x = P.map (g ∘ (fun ω ↦ (z ω,w ω))) := Measure.map_congr point
  have cf := conditional (P := P) mz mw m
  have ht := condDistrib_congr_left (X := z) (mβ := inferInstanceAs (MeasurableSpace Z)) point
  filter_upwards [ae_of_ae_map (mz.prodMk mw).aemeasurable h,
    ae_of_ae_map mz.aemeasurable cf,
    point, ae_of_ae_map mx.aemeasurable (on_support (P.map x)),
    conditional_positive mz mx] with ω ha hcf he hs hc
  refine Adds.to_logs ?_ (positive.mono hs) hc
  rw [hl,ht,hcf,he]
  exact ha

end DimensionLift
end
