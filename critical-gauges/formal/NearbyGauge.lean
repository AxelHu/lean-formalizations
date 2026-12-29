import NearbySavings

/-! The gauge survives a further Lipschitz mapping of the source
(e.g. restoring the original affine coordinates). It therefore
yields one carrier for the physical system and all its readings. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open FlagRecovery.Barrier FlagRecovery.Barrier.Passage Critical.Selected
open scoped ENNReal
namespace Critical.Cantor.Near
open Walk Tree Quad Jets Fibre Projection

variable {K : Set Point} {μ : Measure Point} {z : Params} {p : ℝ}

theorem volume_bound {c : ℝ} (hc : 0 < c) :
    (volume : Measure ℝ) ≤ Measure.mkMetric (binaryGauge 1 c) := by
  rw [← hausdorffMeasure_real]
  apply Measure.mkMetric_mono
  filter_upwards with r
  have a : 0 < Real.log 2 := log_pos (by norm_num)
  have b : 0 ≤ Real.log 2 * c * Real.sqrt 2 * wave (-Real.log r.toReal / Real.log 2) :=
    mul_nonneg (by positivity) (wave_nonneg _)
  have l := ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr b)
  rw [ENNReal.ofReal_one] at l
  exact le_mul_of_one_le_right bot_le l

theorem singular (h : CommonGauge K μ) {g : Point → ℝ} {L : NNReal}
    (lip : LipschitzOnWith L g K) : (μ.map g).MutuallySingular volume := by
  obtain ⟨c,hc,Y,_,_,_,_,all⟩ := h
  obtain ⟨m,f,b⟩ := all g L lip
  exact ⟨(g '' Y)ᶜ,m.compl,f,by rw [compl_compl]; exact bot_unique ((volume_bound hc _) |>.trans b.le)⟩

theorem common_gauge (k : Small z) (a : Balance z p)
    {T : Point → Point} {D : NNReal} (d : LipschitzWith D T) :
    CommonGauge (T '' k.limitSet) ((source k a.1).map T) := by
  obtain ⟨c,pc,X,compact,full,null⟩ := direct_carrier k a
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
  let U n := X n ∩ k.limitSet
  let Y := ⋃ n, U n
  have sub : Y ⊆ k.limitSet := iUnion_subset fun _ => inter_subset_right
  have sm : Y ⊆ ⋃ n, X n := iUnion_mono fun _ => inter_subset_left
  have comp (n : ℕ) : IsCompact (U n) := (compact n).inter k.compact
  have fy : (source k a.1) Yᶜ = 0 := by
    have t : ∀ᵐ z ∂source k a.1, z ∈ ⋃ n, X n := ae_iff.mpr full
    apply ae_iff.mp
    filter_upwards [t,source_full k a.1] with z hz hk
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,hi,hk⟩
  have ny := measure_mono_null sm null
  have ty : MeasurableSet (T '' Y) := by
    unfold Y
    rw [image_iUnion]
    exact MeasurableSet.iUnion fun i => ((comp i).image d.continuous).measurableSet
  have ft : ((source k a.1).map T) (T '' Y)ᶜ = 0 := by
    rw [Measure.map_apply d.continuous.measurable ty.compl]
    exact measure_mono_null (fun z hz h => hz ⟨z,h,rfl⟩) fy
  have holder : HolderOnWith D 1 T Y := by
    simpa only [HolderOnWith,LipschitzOnWith,NNReal.coe_one,ENNReal.rpow_one] using
      (d.lipschitzOnWith (s := Y))
  have reduced : ModulusOn 1 0 T Y := by simpa using holder_modulus holder
  have nt := reduced.null (by constructor <;> norm_num) le_rfl zero_lt_one pc (by simpa using ny)
  refine ⟨b,pb,T '' Y,image_mono sub,ty,ft,
    le_bot_iff.mp (((binary_comparison zero_lt_one room) _).trans nt.le),?_⟩
  intro g B hg
  have my : MeasurableSet (g '' (T '' Y)) := by
    unfold Y
    rw [image_iUnion,image_iUnion]
    exact MeasurableSet.iUnion fun i =>
      (((comp i).image d.continuous).image_of_continuousOn
        (hg.continuousOn.mono (image_mono inter_subset_right))).measurableSet
  have incl : ∀ᵐ x ∂(source k a.1).map T, x ∈ T '' k.limitSet :=
    (show ∀ᵐ x ∂(source k a.1).map T, x ∈ T '' Y from ae_iff.mpr ft).mono
      fun _ hx => image_mono sub hx
  have mg := hg.continuousOn.aemeasurable (μ := (source k a.1).map T)
    (k.compact.image d.continuous).measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem incl] at mg
  refine ⟨my,?_,?_⟩
  · rw [Measure.map_apply_of_aemeasurable mg my.compl]
    exact measure_mono_null (fun z hz h => hz ⟨z,h,rfl⟩) ft
  · have hold : HolderOnWith B 1 g (T '' Y) := by
      simpa only [HolderOnWith,LipschitzOnWith,NNReal.coe_one,ENNReal.rpow_one] using
        hg.mono (image_mono sub)
    have small : ModulusOn 1 0 g (T '' Y) := by simpa using holder_modulus hold
    have nz := small.null (by constructor <;> norm_num) le_rfl zero_lt_one pc (by simpa using nt)
    exact le_bot_iff.mp (((binary_comparison zero_lt_one room) _).trans nz.le)

theorem common_chart (k : Small z) (a : Balance z p) : CommonGauge k.limitSet (source k a.1) := by
  have d : LipschitzWith 1 (id : Point → Point) := LipschitzWith.of_dist_le_mul (by simp)
  simpa using common_gauge k a d

end Critical.Cantor.Near
end
