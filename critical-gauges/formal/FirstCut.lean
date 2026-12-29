import ConditionalScreens
import ExactScale

/-! Pay only for the first affordable prefix. Charging an antichain
eliminates the summation over all good times in the paper argument. -/

noncomputable section
open FlagRecovery.Barrier.Passage MeasureTheory Measure Metric Filter Topology Set
open scoped ENNReal
namespace Critical.Selected

variable {Ω J E : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

def first (P : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  {x | x ∈ P n ∧ ∀ m < n, x ∉ P m}

omit [MeasurableSpace Ω] in
theorem first_disjoint (P : ℕ → Set Ω) : Pairwise (fun i j => Disjoint (first P i) (first P j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro x xi xj
  rcases ne.lt_or_gt with h|h
  · exact xj.2 i h xi.1
  · exact xi.2 j h xj.1

theorem first_measurable {P : ℕ → Set Ω} (h : ∀ n, MeasurableSet (P n)) (n : ℕ) :
    MeasurableSet (first P n) := by
  have eq : first P n = P n ∩ ⋂ m < n, (P m)ᶜ := by
    ext x
    simp only [first,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_compl_iff]
  rw [eq]
  exact (h n).inter (MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => (h m).compl)

def reached (P B : ℕ → Set Ω) : Set Ω := ⋃ n, first P n ∩ B n

/-- At the first good prefix only a uniform bound for one fresh tail is needed. -/
theorem first_bad {μ : Measure Ω} [IsProbabilityMeasure μ] {P B : ℕ → Set Ω}
    (meas : ∀ n, MeasurableSet (P n)) (hit : ∀ᵐ x ∂μ, ∃ n, x ∈ P n)
    {δ : ℝ≥0∞} (bad : ∀ n, μ (first P n ∩ (B n)ᶜ) ≤ μ (first P n) * δ) :
    μ (reached P B)ᶜ ≤ δ := by
  classical
  have sub : (reached P B)ᶜ ≤ᶠ[ae μ] ⋃ n, first P n ∩ (B n)ᶜ := by
    filter_upwards [hit] with x hx
    intro no
    let n := Nat.find hx
    have a : x ∈ first P n := ⟨Nat.find_spec hx,fun _ lt => Nat.find_min hx lt⟩
    exact mem_iUnion.mpr ⟨n,a,fun he => no (mem_iUnion.mpr ⟨n,a,he⟩)⟩
  have mass : ∑' n, μ (first P n) ≤ 1 := by
    simpa only [measure_univ] using tsum_measure_le_measure_univ (μ := μ)
      (fun n => (first_measurable meas n).nullMeasurableSet)
      (fun _ _ ne => (first_disjoint P ne).aedisjoint)
  refine (measure_mono_ae sub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum bad).trans ?_))
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul' mass (le_refl δ)).trans (one_mul δ).le

omit [MeasurableSpace E] [BorelSpace E] in
/-- A selected cut may depend on the desired cost. The first-hit weights
are summed over all lengths inside each conditional distribution. -/
theorem first_budget {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P B : ℕ → Set Ω} (meas : ∀ n, MeasurableSet (P n))
    {s c : ℝ} {b : ℝ≥0∞} (f : Ω → E)
    (localCost : ∀ n, Cover s c (f '' (first P n ∩ B n)) (ν (first P n) * b)) :
    Cover s c (f '' reached P B) b := by
  have mass : ∑' n, ν (first P n) ≤ 1 := by
    simpa only [measure_univ] using tsum_measure_le_measure_univ (μ := ν)
      (fun n => (first_measurable meas n).nullMeasurableSet)
      (fun _ _ ne => (first_disjoint P ne).aedisjoint)
  refine cover_combine _ _ _ ?_ mass localCost
  rw [reached,image_iUnion]

omit [MeasurableSpace J] in
theorem at_first {X : Type*} (i : J → X) (P : ℕ → Set X) (n : ℕ) :
    i ⁻¹' first P n = first (fun m => i ⁻¹' P m) n := rfl

omit [MeasurableSpace J] in
theorem at_reached {X : Type*} (i : J → X) (P B : ℕ → Set X) :
    i ⁻¹' reached P B = reached (fun m => i ⁻¹' P m) (fun m => i ⁻¹' B m) := by
  simp only [reached,preimage_iUnion,preimage_inter,at_first]

variable [Nonempty Ω] [StandardBorelSpace Ω]
  {μ : Measure (J × Ω)} [IsProbabilityMeasure μ]

/-- Apply first cuts on the original probability space, then disintegrate.
The marks can be arbitrary, and the remaining source need not be discrete. -/
theorem cut_carrier {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    {f : J → Ω → E} (mf : ∀ z, Measurable (f z))
    {δ : ℕ → ℝ≥0∞} (small : Tendsto δ atTop (𝓝 0))
    {w : ℕ → ℝ≥0∞} (sum : ∑' i, w i ≠ ∞)
    (P : ℕ → ℕ → ℕ → Set (J × Ω)) (B : ℕ → ℕ → Set (J × Ω))
    (meas : ∀ k i n, MeasurableSet (P k i n))
    (hit : ∀ k i, ∀ᵐ x ∂μ, ∃ n, x ∈ P k i n)
    (bad : ∀ k i n, μ (first (P k i) n ∩ (B k n)ᶜ) ≤ μ (first (P k i) n) * δ k)
    (charge : ∀ᵐ z ∂μ.fst, ∀ k i n,
      Cover s c (f z '' (Prod.mk z ⁻¹' (first (P k i) n ∩ B k n)))
        (μ.condKernel z (Prod.mk z ⁻¹' first (P k i) n) * w i)) :
    ∀ᵐ z ∂μ.fst, ∃ X : Set E, MeasurableSet X ∧
      ((μ.condKernel z).map (f z)) Xᶜ = 0 ∧ Measure.mkMetric (gauge s c) X = 0 := by
  let G k i := reached (P k i) (B k)
  have miss (k : ℕ) : μ (limsup (G k) atTop)ᶜ ≤ δ k :=
    missed fun i => first_bad (meas k i) (hit k i) (bad k i)
  have full : μ (⋃ k, limsup (G k) atTop)ᶜ = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto small
    filter_upwards with k
    exact (measure_mono (compl_subset_compl.mpr
      (subset_iUnion (fun j => limsup (G j) atTop) k))).trans (miss k)
  have ae : ∀ᵐ x ∂μ, x ∈ ⋃ k, limsup (G k) atTop := ae_iff.mpr full
  rw [← μ.disintegrate μ.condKernel] at ae
  filter_upwards [Measure.ae_ae_of_ae_compProd ae,charge] with z hz pay
  let Y (k i : ℕ) := f z '' (Prod.mk z ⁻¹' G k i)
  let Z := ⋃ k, limsup (Y k) atTop
  let ν := Measure.mkMetric (gauge s c) (X := E)
  have cov (k i : ℕ) : Cover s c (Y k i) (w i) := by
    unfold Y G
    rw [at_reached]
    refine first_budget (ν := μ.condKernel z)
      (fun n => (meas k i n).preimage measurable_prodMk_left) (f z) ?_
    intro n
    simpa only [preimage_inter,at_first] using pay k i n
  refine ⟨toMeasurable ν Z,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.map_apply (mf z) (measurableSet_toMeasurable _ _).compl]
    apply ae_iff.mp
    filter_upwards [hz] with x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    apply subset_toMeasurable ν Z
    refine mem_iUnion.mpr ⟨k,mem_limsup_iff_frequently_mem.mpr ?_⟩
    exact (mem_limsup_iff_frequently_mem.mp hk).mono fun i hi => ⟨x,hi,rfl⟩
  · rw [measure_toMeasurable]
    exact measure_iUnion_null fun k => limsup_null hs hc sum (cov k)

end Critical.Selected
