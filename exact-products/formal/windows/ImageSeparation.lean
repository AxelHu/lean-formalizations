import ImagePacking
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! ### RenewalHahn -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory Metric

namespace Common

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {α β ν : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure ν]

omit [MetricSpace Y] [BorelSpace Y] in
lemma shared_test {B : Set Y} (b : MeasurableSet B) (α ν : Measure Y)
    [IsFiniteMeasure α] [IsFiniteMeasure ν] :
    shared α ν ≤ α.real B + ν.real Bᶜ := by
  have h : α ⊓ ν ≤ α := inf_le_left
  have l : α ⊓ ν ≤ ν := inf_le_right
  letI : IsFiniteMeasure (α ⊓ ν) := isFiniteMeasure_of_le α h
  rw [shared, ← measureReal_add_measureReal_compl b]
  exact add_le_add
    (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff.mp h B b))
    (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff.mp l _ b.compl))

/-- Outside a fixed compact set of small source mass, the target cannot
give much weight to a set of sufficiently small source mass. -/
lemma exceptional (α ν : Measure Y) [IsFiniteMeasure α] [IsFiniteMeasure ν]
    [Measure.InnerRegularCompactLTTop ν] {ε : ℝ} (he : 0 < ε) :
    ∃ K : Set Y, IsCompact K ∧ α.real K < ε ∧ ∃ η > (0:ℝ),
      ∀ E, MeasurableSet E → α.real E ≤ η → ν.real (E \ K) ≤ ε := by
  have nn : 0 ≤ ν.real univ := measureReal_nonneg
  let c : ℝ≥0 := ⟨ν.real univ / ε + 1,by positivity⟩
  have hi : ν.real univ / ε < (c:ℝ) := lt_add_one _
  have cp : 0 < (c:ℝ) := (div_nonneg nn he.le).trans_lt hi
  have sc (E : Set Y) : (c • α).real E = (c:ℝ) * α.real E := by
    rw [Measure.real_def,Measure.smul_apply,ENNReal.toReal_smul]
    rfl
  obtain ⟨H,hm,hu,hl⟩ := hahn_decomposition ν (c • α)
  have small : α.real H < ε := by
    apply lt_of_mul_lt_mul_left _ cp.le
    rw [← sc]
    exact lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top ν _) (hu H hm (Subset.refl H)))
      ((measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_lt
        ((div_lt_iff₀ he).mp hi))
  obtain ⟨K,ks,kc,t⟩ := hm.exists_isCompact_diff_lt (measure_ne_top ν _)
    (ENNReal.ofReal_ne_zero_iff.mpr (half_pos he))
  have t' : ν.real (H \ K) < ε/2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν _)).mp t
  refine ⟨K,kc,(measureReal_mono ks (measure_ne_top _ _)).trans_lt small,
    ε/2/(c:ℝ),by positivity,?_⟩
  intro E hmE ha
  have l : ν.real (E \ H) ≤ ε/2 := by
    have e := hl (E \ H) (hmE.diff hm) (fun _ h ↦ h.2)
    have l' : ν.real (E \ H) ≤ (c • α).real (E \ H) :=
      ENNReal.toReal_mono (measure_ne_top _ _) e
    rw [sc] at l'
    refine l'.trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ cp).mp ((measureReal_mono diff_subset (measure_ne_top _ _)).trans ha)
  have u : E \ K ⊆ (E \ H) ∪ (H \ K) := by
    rintro x ⟨hx,hx'⟩
    by_cases m : x ∈ H
    · exact Or.inr ⟨m,hx'⟩
    exact Or.inl ⟨hx,m⟩
  refine (measureReal_mono u (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ?_)
  linarith

end Common

end RenewalWindow
end

/-! ### RenewalTarget -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory Metric

namespace Common

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {α β ν : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure ν]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

lemma thick_bound {K : Set Y} (hk : IsCompact K) {ε : ℝ} (he : α.real K < ε) :
    ∃ d > (0:ℝ), ∀ ρ ∈ Ioo 0 d, α.real (cthickening ρ K) < ε := by
  have h := tendsto_measure_cthickening_of_isClosed
    (μ := α) ⟨1,one_pos,measure_ne_top _ _⟩ hk.isClosed
  have t : Tendsto (fun r ↦ α.real (cthickening r K)) (𝓝 0) (𝓝 (α.real K)) :=
    (ENNReal.tendsto_toReal (measure_ne_top α K)).comp h
  obtain ⟨d,hd,b⟩ := Metric.eventually_nhds_iff.mp (t.eventually (gt_mem_nhds he))
  refine ⟨d,hd,fun ρ hρ ↦ b ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos hρ.1]
  exact hρ.2

omit [MetricSpace Y] [BorelSpace Y] in
lemma real_map (μ : Measure X) {f : X → Y} (h : Measurable f)
    {E : Set Y} (hm : MeasurableSet E) :
    (μ.map f).real E = μ.real (f ⁻¹' E) := by
  rw [Measure.real_def,Measure.map_apply h hm,Measure.real_def]

/-- Only the limiting observable needs the gap property. In particular,
neither injectivity nor an inverse inequality occurs in this statement. -/
theorem fixed_target (ν : Measure Y) [IsFiniteMeasure ν] [Measure.InnerRegularCompactLTTop ν]
    {f : X → Y} (hf : Measurable f) (gap : Gaps (μ.map f))
    {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    ∃ r > (0:ℝ), ∀ ρ ∈ Ioo 0 r, ∀ g : X → Y, Measurable g →
      (∀ x, dist (f x) (g x) ≤ ρ) →
      μ.real {x | dist (f x) (g x) < u * ρ} ≤ a/5 →
      shared (μ.map g) ν < a := by
  have ep : 0 < a/5 := by positivity
  obtain ⟨K,hK,km,η,hη,lk⟩ := exceptional (μ.map f) ν ep
  obtain ⟨d,hd,kt⟩ := thick_bound hK km
  obtain ⟨b,hb,kb⟩ := gap 1 one_pos (u/2) (half_pos hu) (min η (a/5)) (lt_min hη ep)
  refine ⟨min b d,lt_min hb hd,?_⟩
  intro ρ hρ g hg shift loss
  obtain ⟨B,hB,be,close⟩ := kb ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 (min_le_left _ _)⟩
  have k : (μ.map g).real K < a/5 := by
    refine lt_of_le_of_lt ?_ (kt ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 (min_le_right _ _)⟩)
    rw [real_map μ hg hK.measurableSet, real_map μ hf isClosed_cthickening.measurableSet]
    exact measureReal_mono (fun x hx ↦ mem_cthickening_of_dist_le _ _ _ _ hx (shift x))
      (measure_ne_top _ _)
  have cover : g ⁻¹' B ⊆ f ⁻¹' Bᶜ ∪ {x | dist (f x) (g x) < u * ρ} := by
    intro x h
    by_cases hx : f x ∈ B
    · exact Or.inr ((close (f x) hx (g x) h (by rw [one_mul]; exact shift x)).trans_lt
        (mul_lt_mul_of_pos_right (half_lt_self hu) hρ.1))
    exact Or.inl hx
  have l := lk Bᶜ hB.measurableSet.compl (le_min_iff.mp be).1
  have gB : (μ.map g).real B ≤ a/5 + a/5 := by
    rw [real_map μ hg hB.measurableSet]
    have w := (le_min_iff.mp be).2
    rw [real_map μ hf hB.measurableSet.compl] at w
    exact (measureReal_mono cover (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add w loss))
  have n : ν.real (B ∪ K)ᶜ ≤ a/5 := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans l
    exact fun _ hx ↦ ⟨fun b ↦ hx (Or.inl b),fun e ↦ hx (Or.inr e)⟩
  refine lt_of_le_of_lt (shared_test (hB.measurableSet.union hK.measurableSet) (μ.map g) ν) ?_
  linarith [measureReal_union_le (μ := μ.map g) B K]

end Common

end RenewalWindow
end

/-! ### RenewalImages -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory Metric

namespace Common

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {α β ν : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure ν]
variable {X P : Type*} [MeasurableSpace X]
    [MetricSpace P] {F : P → X → Y} {S : Set P} {μ : Measure X}
    [IsFiniteMeasure μ]

/-- A rank-free criterion. Each single image has gaps. The radii and
exceptional sets do not have to be uniform in the family. -/
structure Images (μ : Measure X) (F : P → X → Y) (S : Set P) : Prop where
  meas : ∀ i ∈ S, Measurable (F i)
  move : ∀ i ∈ S, ∀ j ∈ S, ∀ x, dist (F i x) (F j x) ≤ dist i j
  gap : ∀ i ∈ S, Gaps (μ.map (F i))
  diff : Separate μ univ F S

theorem Images.finite (h : Images μ F S) (hs : IsCompact S)
    (ν : Measure Y) [IsFiniteMeasure ν] [Measure.InnerRegularCompactLTTop ν]
    {a : ℝ} (ha : 0 < a) :
    {i ∈ S | a ≤ shared (μ.map (F i)) ν}.Finite := by
  by_contra inf
  obtain ⟨i,hi,acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact inf hs
    (fun _ e ↦ e.1)
  obtain ⟨u,hu,uh⟩ := h.diff (a/5) (by positivity)
  obtain ⟨r,hr,rh⟩ := fixed_target ν (h.meas i hi) (h.gap i hi) ha hu
  obtain ⟨j,⟨l,hj,le⟩,ne⟩ := accPt_iff_nhds.mp acc (ball i r) (ball_mem_nhds i hr)
  have d : dist i j ∈ Ioo 0 r :=
    ⟨dist_pos.mpr ne.symm,by rw [dist_comm]; exact l⟩
  have low := uh i hi j hj ne.symm
  rw [univ_inter] at low
  exact le.not_gt (rh _ d (F j) (h.meas j hj) (h.move i hi j hj) low)

theorem Images.countable (h : Images μ F S)
    (T : ℕ → Set P) (ht : ∀ n, IsCompact (T n)) (he : S = ⋃ n, T n)
    (ν : Measure Y) [IsFiniteMeasure ν] [Measure.InnerRegularCompactLTTop ν] :
    {i ∈ S | ¬ (μ.map (F i)) ⟂ₘ ν}.Countable := by
  have m : ∀ n i, i ∈ T n → i ∈ S := fun n i hi ↦ he.symm ▸ mem_iUnion.mpr ⟨n,hi⟩
  have c : ∀ n, Images μ F (T n) := fun n ↦ {
    meas := fun i hi ↦ h.meas i (m n i hi)
    move := fun i hi j hj ↦ h.move i (m n i hi) j (m n j hj)
    gap := fun i hi ↦ h.gap i (m n i hi)
    diff := by
      intro e ep
      obtain ⟨u,hp,g⟩ := h.diff e ep
      exact ⟨u,hp,fun i hi j hj ↦ g i (m n i hi) j (m n j hj)⟩ }
  have b : ∀ n k : ℕ, {i ∈ T n |
      1 / ((k:ℝ)+1) ≤ shared (μ.map (F i)) ν}.Countable :=
    fun n k ↦ ((c n).finite (ht n) ν (by positivity)).countable
  refine (Set.countable_iUnion (fun n ↦ Set.countable_iUnion (b n))).mono ?_
  rintro i ⟨hi,hu⟩
  rw [he] at hi
  obtain ⟨n,hn⟩ := mem_iUnion.mp hi
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (shared_pos.mpr hu)
  exact mem_iUnion₂.mpr ⟨n,k,hn,hk.le⟩

end Common

end RenewalWindow
end
