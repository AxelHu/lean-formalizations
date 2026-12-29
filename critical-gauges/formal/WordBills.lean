import ChartGrid

/-! Going from prefix information to a conditional word bill.
Only words with nonempty successful part are charged. -/
noncomputable section
open FlagRecovery.Barrier.Passage MeasureTheory Measure Metric Filter Topology Set
open scoped ENNReal
namespace Critical.Selected

variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] {I : Type} [Fintype I]

def WordCharts (ν : Measure Ω) (B : Set Ω) (f : Ω → E)
    (K L : ℝ) (v : Ω → I → ℝ) (info : Ω → ℝ) (U : Set Ω) : Prop :=
  ∃ (A : Type) (_ : Countable A) (w : Ω → A),
    (∀ a, MeasurableSet (w ⁻¹' {a})) ∧
    ∀ a, ∀ y ∈ (U ∩ w ⁻¹' {a}) ∩ B,
      w ⁻¹' {a} ⊆ U ∧ ENNReal.ofReal (Real.exp (-info y)) ≤ ν (w ⁻¹' {a}) ∧
      scaledChart (f '' ((w ⁻¹' {a}) ∩ B)) K L (v y)

theorem cover_empty (s c : ℝ) (p : ℝ≥0∞) : Cover s c (∅ : Set E) p :=
  ⟨Empty,inferInstance,fun _ => ∅,empty_subset _,by simp⟩

theorem word_bill {ν : Measure Ω} {U B : Set Ω} (mU : MeasurableSet U)
    {f : Ω → E} {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    {v : Ω → I → ℝ} {info : Ω → ℝ} (words : WordCharts ν B f K L v info U)
    {s c H : ℝ} (bound : ∀ x ≥ (0:ℝ), ∀ r ≤ ENNReal.ofReal (Real.exp (-x)),
      gauge s c r ≤ ENNReal.ofReal (Real.exp (H - s*x + c * wave x)))
    {i : ℕ} (x : Ω → ℝ)
    (save : ∀ y ∈ U, 0 ≤ x y ∧
      chartOverhead I K L H + i + c * wave (x y) <
        s*x y - excess (v y) (x y) - info y) :
    Cover s c (f '' (U ∩ B)) (ν U * ENNReal.ofReal (Real.exp (-(i:ℝ)))) := by
  obtain ⟨A,inst,w,mw,hw⟩ := words
  let V a := U ∩ w ⁻¹' {a}
  have localCover (a : A) : Cover s c (f '' (V a ∩ B))
      (ν (V a) * ENNReal.ofReal (Real.exp (-(i:ℝ)))) := by
    rcases (V a ∩ B).eq_empty_or_nonempty with eq|⟨y,hy⟩
    · rw [eq,image_empty]
      apply cover_empty
    obtain ⟨sub,mass,chart⟩ := hw a y hy
    obtain ⟨hx,cut⟩ := save y hy.1.1
    have eq : V a = w ⁻¹' {a} := inter_eq_self_of_subset_right sub
    rw [eq]
    obtain ⟨J,ct,Y,inc,price⟩ := chart_price bound hK hL chart hx
    refine ⟨J,ct,Y,inc, price.trans (le_trans ?_ (mul_le_mul' mass (le_refl _)))⟩
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  have dis : Pairwise (Function.onFun Disjoint V) := by
    intro a b ne
    exact disjoint_left.mpr fun y ha hb =>
      ne ((show w y = a from ha.2).symm.trans hb.2)
  have sum : ∑' a, ν (V a) ≤ ν U := by
    rw [← measure_iUnion dis (fun a => mU.inter (mw a))]
    exact measure_mono (iUnion_subset fun _ => inter_subset_left)
  choose J ins Y sub price using localCover
  letI (a : A) : Countable (J a) := ins a
  refine ⟨Σ a, J a,inferInstance,fun j => Y j.1 j.2,?_,?_⟩
  · rintro _ ⟨y,⟨hy,good⟩,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (sub (w y) ⟨y,⟨⟨hy,rfl⟩,good⟩,rfl⟩)
    exact mem_iUnion.mpr ⟨⟨w y,j⟩,hj⟩
  · rw [ENNReal.tsum_sigma']
    refine (ENNReal.tsum_le_tsum price).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul' sum (le_refl _)

theorem summable_decay : ∑' i : ℕ, ENNReal.ofReal (Real.exp (-(i:ℝ))) ≠ ∞ := by
  simp_rw [show ∀ i : ℕ, -(i:ℝ) = i * (-1:ℝ) by simp,Real.exp_nat_mul,
    ENNReal.ofReal_pow (Real.exp_pos _).le]
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt
    (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))).ne'

end Critical.Selected
