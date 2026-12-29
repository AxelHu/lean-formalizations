import RenewalIndependent

/-! Given a countable observation, coarsening what is known cannot
lower the entropy needed to describe a further observation. The
prediction used below is the product of the true first marginal with
the conditional law attached to the coarser value. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal.Report

variable {Ω I J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable I] [Countable J] [Countable K]

omit [Countable J] in
theorem row_mass (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Report Ω J)
    (X : Report Ω I) (j : J) :
    HasSum (fun i => mass μ (Y.pair X) (j,i)) (mass μ Y j) := by
  let s := fun i => (Y.pair X).fibre (j,i)
  have cover : (⋃ i, s i) = Y.fibre j := by
    ext w
    refine ⟨fun h => ?_, fun h => mem_iUnion.mpr ⟨X w,Prod.ext h rfl⟩⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact congrArg Prod.fst hi
  have disj : Pairwise (Function.onFun Disjoint s) :=
    fun i k ne => (Y.pair X).separate (show (j,i) ≠ (j,k) from fun eq => ne (Prod.mk.inj eq).2)
  have e := hasSum_integral_iUnion (s := s) (fun _ => (Y.pair X).fibre_m _)
    disj ((integrable_const (μ := μ) (1 : ℝ)).integrableOn (s := ⋃ i, s i))
  simpa only [cover,setIntegral_const,smul_eq_mul,mul_one] using e

theorem predict_post {Y : Report Ω J} {X : Report Ω I} (g : J → K)
    (cy : FiniteCost μ Y) (cp : FiniteCost μ ((Y.post g).pair X)) :
    FiniteCost μ (Y.pair X) ∧
    H μ (Y.pair X) - H μ Y ≤ H μ ((Y.post g).pair X) - H μ (Y.post g) := by
  let Z := Y.post g
  let q := fun z : J × I =>
    mass μ Y z.1 * (mass μ (Z.pair X) (g z.1,z.2) / mass μ Z (g z.1))
  have nnq : 0 ≤ q :=
    fun _ => mul_nonneg (nn _ _ _) (div_nonneg (nn _ _ _) (nn _ _ _))
  have row (j : J) : HasSum (fun i => q (j,i)) (mass μ Y j) := by
    have h := ((row_mass μ Z X (g j)).div_const (mass μ Z (g j))).mul_left (mass μ Y j)
    by_cases e : mass μ Z (g j) = 0
    · have z : mass μ Y j = 0 := le_antisymm
        ((measureReal_mono (μ := μ) (show Y.fibre j ⊆ Z.fibre (g j) from
          fun _ h => congrArg g h)).trans_eq e) (nn μ Y j)
      simpa only [q,z,zero_mul] using h
    rwa [div_self e, mul_one] at h
  have ht : HasSum q 1 := by
    have eq : (fun j => ∑' i, q (j,i)) = mass μ Y :=
      funext fun j => (row j).tsum_eq
    have hs : Summable q := (summable_prod_of_nonneg nnq).mpr
      ⟨fun j => (row j).summable,eq.symm ▸ (total μ Y).summable⟩
    have e : ∑' z, q z = 1 := by
      rw [hs.tsum_prod, show (∑' j, ∑' i, q (j,i)) = ∑' j, mass μ Y j from
        tsum_congr fun j => (row j).tsum_eq, (total μ Y).tsum_eq]
    exact e ▸ hs.hasSum
  have cz : FiniteCost μ Z := (post_cost cy g).1
  have cost : Integrable (fun w => info μ Y w + (info μ (Z.pair X) w - info μ Z w)) μ :=
    Integrable.add cy (Integrable.sub cp cz)
  have eq : ∀ᵐ w ∂μ, 0 < q (Y.pair X w) ∧ bits (q (Y.pair X w)) =
        info μ Y w + (info μ (Z.pair X) w - info μ Z w) := by
    filter_upwards [live μ Y,live μ (Z.pair X),live μ Z] with w a b c
    change 0 < mass μ Y (Y w) * (mass μ (Z.pair X) (Z.pair X w) / mass μ Z (Z w)) ∧
      bits (mass μ Y (Y w) * (mass μ (Z.pair X) (Z.pair X w) / mass μ Z (Z w))) = _
    refine ⟨mul_pos a (div_pos b c),?_⟩
    rw [bits_mul a (div_pos b c)]
    unfold info bits
    rw [Real.log_div b.ne' c.ne']
    ring
  have h := predict (μ := μ) (X := Y.pair X) nnq ht cost eq
  have cp' : FiniteCost μ (Z.pair X) := cp
  have ci : Integrable (fun x => info μ (Z.pair X) x - info μ Z x) μ :=
    Integrable.sub cp' cz
  rw [integral_add cy ci,integral_sub cp' cz] at h
  exact ⟨h.1, sub_le_iff_le_add'.mpr h.2⟩

end Renewal.Report
end
