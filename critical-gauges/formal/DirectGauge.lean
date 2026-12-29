import DirectSavings
import BinaryGauge

/-! A single full-mass carrier for every Lipschitz reading, with a
strictly larger gauge than length. The existence statement and its
coefficient are independent of the linear projection theorem. -/
noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open FlagRecovery.Barrier FlagRecovery.Barrier.Passage Critical.Selected
namespace Critical.Cantor.Projection
open Walk Tree Quad Jets Fibre

variable {K : Set Point} {p : ℝ}

def CommonGauge (K : Set Point) (μ : Measure Point) :=
  ∃ b > 0, ∃ Y ⊆ K, MeasurableSet Y ∧ μ Yᶜ = 0 ∧
    Measure.mkMetric (binaryGauge 1 b) Y = 0 ∧
    ∀ (g : Point → ℝ) (L : NNReal), LipschitzOnWith L g K →
      MeasurableSet (g '' Y) ∧ μ.map g (g '' Y)ᶜ = 0 ∧
        Measure.mkMetric (binaryGauge 1 b) (g '' Y) = 0

theorem common_gauge (k : Attractor K) (hp : Range p) (rates : EqualRates K (source k hp) p) :
    CommonGauge K (source k hp) := by
  obtain ⟨c,pc,X,compact,full,null⟩ := direct_carrier k hp rates
  let L := Real.log 2 * Real.sqrt 2 * Real.sqrt (1 / Real.log 2)
  have pl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have pL : 0 < L := by unfold L; positivity
  let b := (c/2)/L
  have pb : 0 < b := by unfold b; positivity
  have room : Real.log 2*b*Real.sqrt 2*Real.sqrt (1/Real.log 2) < c := by
    rw [show Real.log 2*b*Real.sqrt 2*Real.sqrt (1/Real.log 2) = b*L by unfold L; ring]
    unfold b
    rw [div_mul_cancel₀ _ pL.ne']
    exact half_lt_self pc
  let U n := X n ∩ K
  let Y := ⋃ n, U n
  have sub : Y ⊆ K := iUnion_subset fun _ => inter_subset_right
  have sm : Y ⊆ ⋃ n, X n := iUnion_mono fun _ => inter_subset_left
  have comp (n : ℕ) : IsCompact (U n) := (compact n).inter k.compact
  have fy : (source k hp) Yᶜ = 0 := by
    have a : ∀ᵐ z ∂source k hp, z ∈ ⋃ n, X n := ae_iff.mpr full
    apply ae_iff.mp
    filter_upwards [a,source_full k hp] with z hz hk
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,hi,hk⟩
  have ny := measure_mono_null sm null
  refine ⟨b,pb,Y,sub,MeasurableSet.iUnion (fun n => (comp n).measurableSet),fy,
    le_bot_iff.mp (((binary_comparison zero_lt_one room) Y).trans ny.le),?_⟩
  intro g D hg
  have my : MeasurableSet (g '' Y) := by
    unfold Y
    rw [image_iUnion]
    exact MeasurableSet.iUnion fun i =>
      ((comp i).image_of_continuousOn (hg.continuousOn.mono inter_subset_right)).measurableSet
  have mg := hg.continuousOn.aemeasurable (μ := source k hp) k.compact.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem (source_full k hp)] at mg
  refine ⟨my,?_,?_⟩
  · rw [Measure.map_apply_of_aemeasurable mg my.compl]
    exact measure_mono_null (fun z hz h => hz ⟨z,h,rfl⟩) fy
  · have holder : HolderOnWith D 1 g Y := by
      simpa only [HolderOnWith,LipschitzOnWith,NNReal.coe_one,ENNReal.rpow_one] using hg.mono sub
    have reduced : ModulusOn 1 0 g Y := by simpa using holder_modulus holder
    have nz := reduced.null (by constructor <;> norm_num) le_rfl zero_lt_one pc (by simpa using ny)
    exact le_bot_iff.mp (((binary_comparison zero_lt_one room) _).trans nz.le)

theorem all_distances {μ : Measure Point} (h : CommonGauge K μ) :
    ∃ b > 0, ∃ Y ⊆ K, MeasurableSet Y ∧ μ Yᶜ = 0 ∧
      ∀ z : Point, MeasurableSet (distance z '' Y) ∧
        μ.map (distance z) (distance z '' Y)ᶜ = 0 ∧
          Measure.mkMetric (binaryGauge 1 b) (distance z '' Y) = 0 := by
  obtain ⟨b,pb,Y,sub,my,fy,_,all⟩ := h
  exact ⟨b,pb,Y,sub,my,fy,fun z => all _ _ (distance_lip z).lipschitzOnWith⟩

end Critical.Cantor.Projection
