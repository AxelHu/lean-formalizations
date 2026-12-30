import DistantWindow
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Regular

/-! ### RenewalPacking -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory
namespace Common

variable {X Y P : Type*} [MetricSpace X] [MeasurableSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {A : Set X} {F : P → X → Y} {a : ℝ}

/-- Testing on a retained compact set. In particular, a submeasure
of mass at least a under both laws implies this inequality. -/
def Reaches (μ : Measure X) (ν : Measure Y) (A : Set X) (f : X → Y) (a : ℝ) :=
  ∀ B ⊆ A, IsCompact B → a ≤ ν.real (f '' B) + μ.real (A \ B)

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] in
lemma compact_common {s : Finset P} {G : P → Set X} (h : IsCompact A)
    (hg : ∀ j ∈ s, IsCompact (G j)) :
    IsCompact (A ∩ ⋂ j ∈ s, G j) := by
  exact h.inter_right (isClosed_biInter fun j hj ↦ (hg j hj).isClosed)

omit [MetricSpace X] in
lemma discard {s : Finset P} {G : P → Set X} {η : ℝ}
    (hg : ∀ j ∈ s, μ.real (A \ G j) ≤ η) :
    μ.real (A \ (A ∩ ⋂ j ∈ s, G j)) ≤ s.card * η := by
  have hs : A \ (A ∩ ⋂ j ∈ s, G j) ⊆ ⋃ j ∈ s, A \ G j := by
    rintro x ⟨hx,hn⟩
    by_contra hc
    refine hn ⟨hx,mem_iInter₂.mpr fun j hj ↦ ?_⟩
    by_contra hm
    exact hc (mem_iUnion₂.mpr ⟨j,hj,hx,hm⟩)
  refine (measureReal_mono hs (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s (fun j ↦ A \ G j)).trans ?_)
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum hg : ∑ j ∈ s, μ.real (A \ G j) ≤ ∑ _j ∈ s, η)

/-- A different deletion is allowed for every pair. No comparison of
the target measure with a fixed reference volume is needed. -/
theorem pack (hA : IsCompact A) (s : Finset P)
    (hc : ∀ i ∈ s, ContinuousOn (F i) A)
    (ha : ∀ i ∈ s, Reaches μ ν A (F i) a)
    (G : P → P → Set X) {η : ℝ}
    (hg : ∀ i ∈ s, ∀ j ∈ s, IsCompact (G i j) ∧ μ.real (A \ G i j) ≤ η)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i '' G i j) (F j '' G j i)) :
    s.card * (a - s.card * η) ≤ ν.real Set.univ := by
  let B : P → Set X := fun i ↦ A ∩ ⋂ j ∈ s, G i j
  have hb : ∀ i ∈ s, IsCompact (B i) :=
    fun i hi ↦ compact_common hA fun j hj ↦ (hg i hi j hj).1
  have sub : ∀ i, B i ⊆ A := fun _ ↦ inter_subset_left
  have lower : ∀ i ∈ s, a - s.card * η ≤ ν.real (F i '' B i) := by
    intro i hi
    have l : μ.real (A \ B i) ≤ s.card * η :=
      discard fun j hj ↦ (hg i hi j hj).2
    linarith [ha i hi (B i) (sub i) (hb i hi)]
  have dp : (↑s : Set P).PairwiseDisjoint (fun i ↦ F i '' B i) := by
    intro i hi j hj hn
    exact (hd i hi j hj hn).mono
      (Set.image_mono fun _ hx ↦ mem_iInter₂.mp hx.2 j hj)
      (Set.image_mono fun _ hx ↦ mem_iInter₂.mp hx.2 i hi)
  have hm : ∀ i ∈ s, MeasurableSet (F i '' B i) := fun i hi ↦
    ((hb i hi).image_of_continuousOn ((hc i hi).mono (sub i))).measurableSet
  calc
    _ = ∑ _i ∈ s, (a - (s.card:ℝ) * η) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, ν.real (F i '' B i) := Finset.sum_le_sum lower
    _ = ν.real (⋃ i ∈ s, F i '' B i) :=
      (measureReal_biUnion_finset dp hm (fun _ _ ↦ measure_ne_top _ _)).symm
    _ ≤ _ := measureReal_mono (subset_univ _) (measure_ne_top _ _)

end Common

end RenewalWindow
end

/-! ### RenewalGaps -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory
namespace Common

variable {X Y P : Type*} [MetricSpace X] [MeasurableSpace X]
  [MetricSpace Y] [MetricSpace P]
  {μ : Measure X} [IsFiniteMeasure μ]
  {A : Set X} {F : P → X → Y} {S : Set P} {L : ℝ}

/-- On most of the law a distance in the scale window is impossible.
No independence or regular density is included in this hypothesis. -/
def Gaps (μ : Measure X) : Prop :=
  ∀ C > (0:ℝ), ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∃ r > (0:ℝ),
    ∀ ρ ∈ Ioo 0 r, ∃ B : Set X, IsCompact B ∧ μ.real Bᶜ ≤ η ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ C * ρ → dist x y ≤ ε * ρ

/-- Small values of the difference normalized by parameter distance. -/
def Separate (μ : Measure X) (A : Set X) (F : P → X → Y) (S : Set P) : Prop :=
  ∀ η > (0:ℝ), ∃ u > (0:ℝ), ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    μ.real (A ∩ {x | dist (F i x) (F j x) < u * dist i j}) ≤ η

structure Chart (F : P → X → Y) (A : Set X) (S : Set P) (L : ℝ) : Prop where
  pos : 0 < L
  cont : ∀ i ∈ S, Continuous (F i)
  move : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ A, dist (F i x) (F j x) ≤ dist i j
  upper : ∀ i ∈ S, ∀ x ∈ A, ∀ y ∈ A, dist (F i x) (F i y) ≤ L * dist x y
  lower : ∀ i ∈ S, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ L * dist (F i x) (F i y)

omit [MeasurableSpace X] in
lemma Chart.exclude (c : Chart F A S L) {B : Set X} {i j : P} {u ε : ℝ}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (e : L * ε < u)
    (h : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ L * dist i j → dist x y ≤ ε * dist i j)
    {x y : X} (xa : x ∈ A) (ya : y ∈ A) (xb : x ∈ B) (yb : y ∈ B)
    (hy : u * dist i j ≤ dist (F i y) (F j y)) : F i x ≠ F j y := by
  intro eq
  have a := c.lower i hi x xa y ya
  rw [eq,dist_comm (F j y)] at a
  have b := h x xb y yb (a.trans
    (mul_le_mul_of_nonneg_left (c.move i hi j hj y ya) c.pos.le))
  have d := (c.upper i hi y ya x xa).trans
    (mul_le_mul_of_nonneg_left ((dist_comm y x).le.trans b) c.pos.le)
  rw [eq, ← mul_assoc] at d
  exact (mul_lt_mul_of_pos_right e (dist_pos.mpr hne)).not_ge (hy.trans d)

lemma separated_pieces (c : Chart F A S L) (hA : IsCompact A)
    (gap : Gaps μ) (hz : Separate μ A F S) {η : ℝ} (he : 0 < η) :
    ∃ r > (0:ℝ), ∃ G : P → P → Set X,
      ∀ i ∈ S, ∀ j ∈ S, dist i j < r →
        IsCompact (G i j) ∧ μ.real (A \ G i j) ≤ η ∧
        (i ≠ j → Disjoint (F i '' G i j) (F j '' G j i)) := by
  obtain ⟨u,hu,hs⟩ := hz (η/2) (half_pos he)
  have hp := c.pos
  let ε := u / 2 / L
  have el : L * ε < u := by
    dsimp [ε]
    rw [mul_div_cancel₀ _ hp.ne']
    exact half_lt_self hu
  obtain ⟨r,hr,h⟩ := gap L hp ε (by unfold ε; positivity) (η/2) (half_pos he)
  choose! B hb using h
  let G : P → P → Set X := fun i j ↦
    if i = j then A else (A ∩ B (dist i j)) ∩ {x | u * dist i j ≤ dist (F i x) (F j x)}
  refine ⟨r,hr,G,?_⟩
  intro i hi j hj l
  by_cases ij : i = j
  · simp [G,ij,hA,he.le]
  have bu := hb (dist i j) ⟨dist_pos.mpr ij,l⟩
  have ex : A \ G i j ⊆ (B (dist i j))ᶜ ∪
      (A ∩ {x | dist (F i x) (F j x) < u * dist i j}) := by
    rintro x ⟨xa,xn⟩
    by_cases bx : x ∈ B (dist i j)
    · refine Or.inr ⟨xa,?_⟩
      change dist (F i x) (F j x) < u * dist i j
      refine lt_of_not_ge fun e ↦ xn ?_
      dsimp [G]
      rw [if_neg ij]
      exact ⟨⟨xa,bx⟩,e⟩
    exact Or.inl bx
  refine ⟨?_,?_,fun _ ↦ ?_⟩
  · dsimp [G]
    rw [if_neg ij]
    exact (hA.inter_right bu.1.isClosed).inter_right
      (isClosed_le continuous_const ((c.cont i hi).dist (c.cont j hj)))
  · refine (measureReal_mono ex (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans ?_)
    linarith [bu.2.1,hs i hi j hj ij]
  · simp only [G, if_neg ij, if_neg (Ne.symm ij)]
    rw [dist_comm j i]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,⟨⟨xa,xb⟩,_⟩,rfl⟩ ⟨y,⟨⟨ya,yb⟩,z⟩,eq⟩
    change u * dist i j ≤ dist (F j y) (F i y) at z
    rw [dist_comm (F j y)] at z
    exact c.exclude hi hj ij el bu.2.2 xa ya xb yb z eq.symm

end Common

end RenewalWindow
end

/-! ### RenewalFinite -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory
namespace Common

variable {X Y P : Type*} [MetricSpace X] [MeasurableSpace X]
  [MetricSpace Y] [MetricSpace P]
  {μ : Measure X} [IsFiniteMeasure μ]
  {A : Set X} {F : P → X → Y} {S : Set P} {L : ℝ}
variable [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}
  [IsFiniteMeasure ν] {a : ℝ}

/-- One radius works for every choice of centre of the parameter ball.
The conclusion is uniform at a given positive threshold. -/
theorem local_finite (c : Chart F A S L) (hA : IsCompact A)
    (gap : Gaps μ) (hz : Separate μ A F S) (ha : 0 < a) (ν : Measure Y)
    [IsFiniteMeasure ν] :
    ∃ r > (0:ℝ), ∀ p : P, {i ∈ S | dist i p < r ∧ Reaches μ ν A (F i) a}.Finite := by
  obtain ⟨N,hn⟩ := exists_nat_gt (ν.real univ / (a/2) + 1)
  have mn : 0 ≤ ν.real univ := measureReal_nonneg
  have hn' : 0 < (N:ℝ) := lt_trans (by positivity) hn
  have he : 0 < a/2/(N:ℝ) := by positivity
  obtain ⟨d,hd,G,hG⟩ := separated_pieces c hA gap hz he
  refine ⟨d/2,half_pos hd,fun p ↦ ?_⟩
  by_contra inf
  obtain ⟨s,hs,sc⟩ := Set.Infinite.exists_subset_card_eq inf N
  have ht : ∀ i ∈ s, ∀ j ∈ s, dist i j < d := by
    intro i hi j hj
    have u := (hs hi).2.1
    have v := (hs hj).2.1
    linarith [dist_triangle_right i j p]
  have e := pack (μ := μ) (ν := ν) (F := F) (a := a) (η := a/2/(N:ℝ)) hA s
    (fun i hi ↦ (c.cont i (hs hi).1).continuousOn) (fun _ hi ↦ (hs hi).2.2) G
    (fun i hi j hj ↦
      let t := hG i (hs hi).1 j (hs hj).1 (ht i hi j hj)
      ⟨t.1,t.2.1⟩)
    (fun i hi j hj ↦ (hG i (hs hi).1 j (hs hj).1 (ht i hi j hj)).2.2)
  rw [sc, mul_div_cancel₀ _ hn'.ne', show a - a/2 = a/2 by ring] at e
  exact (div_lt_iff₀ (half_pos ha)).mp (show ν.real univ / (a/2) < N by linarith) |>.not_ge e

theorem finite_on (c : Chart F A S L) (hA : IsCompact A)
    (gap : Gaps μ) (hz : Separate μ A F S) (ha : 0 < a) (ν : Measure Y)
    [IsFiniteMeasure ν] {T : Set P} (ht : IsCompact T) :
    {i ∈ S ∩ T | Reaches μ ν A (F i) a}.Finite := by
  obtain ⟨r,hr,h⟩ := local_finite c hA gap hz ha ν
  obtain ⟨t,_,ft,tc⟩ := ht.finite_cover_balls hr
  refine (ft.biUnion (fun i _ ↦ h i)).subset ?_
  rintro i ⟨⟨hi,hm⟩,hc⟩
  obtain ⟨p,hp,hb⟩ := mem_iUnion₂.mp (tc hm)
  exact mem_iUnion₂.mpr ⟨p,hp,hi,Metric.mem_ball.mp hb,hc⟩

end Common

end RenewalWindow
end

/-! ### RenewalCommon -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory
namespace Common

variable {X Y P : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MetricSpace P]
  {μ : Measure X} [IsFiniteMeasure μ]
  {A : Set X} {F : P → X → Y} {S : Set P} {L : ℝ}
variable [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}
  [IsFiniteMeasure ν] {a : ℝ}

/-- The mass of the largest common submeasure. -/
def shared (α β : Measure Y) : ℝ := (α ⊓ β).real univ

omit [MetricSpace Y] [BorelSpace Y] in
lemma shared_pos {α β : Measure Y} [IsFiniteMeasure α] :
    0 < shared α β ↔ ¬ α ⟂ₘ β := by
  have last : α ⊓ β ≠ 0 ↔ (α ⊓ β) univ ≠ 0 := not_congr Measure.measure_univ_eq_zero.symm
  rw [Measure.mutuallySingular_iff_disjoint, disjoint_iff, show (⊥ : Measure Y) = 0 from rfl]
  refine Iff.trans ?_ last.symm
  have mt : (α ⊓ β) univ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top α univ) (Measure.le_iff.mp inf_le_left _ MeasurableSet.univ)
  rw [shared, lt_iff_le_and_ne, and_iff_right measureReal_nonneg, ne_comm,
    measureReal_ne_zero_iff mt]

theorem test {f : X → Y} (hf : Continuous f)
    (h : a ≤ shared ((μ.restrict A).map f) ν) :
    Reaches μ ν A f a := by
  intro B _ hc
  let m := (μ.restrict A).map f ⊓ ν
  have ml : m ≤ (μ.restrict A).map f := inf_le_left
  have mr : m ≤ ν := inf_le_right
  letI : IsFiniteMeasure m := isFiniteMeasure_of_le ν mr
  have meas := (hc.image hf).measurableSet
  change a ≤ m.real univ at h
  rw [← measureReal_add_measureReal_compl meas] at h
  refine h.trans (add_le_add ?_ ?_)
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff.mp mr _ meas)
  · have b := Measure.le_iff.mp ml (f '' B)ᶜ meas.compl
    rw [Measure.map_apply hf.measurable meas.compl,
        Measure.restrict_apply (hf.measurable meas.compl)] at b
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    refine b.trans (measure_mono ?_)
    rintro x ⟨hx,xa⟩
    exact ⟨xa,fun xb ↦ hx (mem_image_of_mem f xb)⟩

theorem finite_shared (c : Chart F A S L) (hA : IsCompact A)
    (gap : Gaps μ) (hz : Separate μ A F S) (ha : 0 < a) (ν : Measure Y)
    [IsFiniteMeasure ν] {T : Set P} (ht : IsCompact T) :
    {i ∈ S ∩ T | a ≤ shared ((μ.restrict A).map (F i)) ν}.Finite := by
  refine (finite_on c hA gap hz ha ν ht).subset ?_
  rintro i ⟨hi,hw⟩
  exact ⟨hi,test (c.cont i hi.1) hw⟩

theorem countable [SigmaCompactSpace P] (c : Chart F A S L) (hA : IsCompact A)
    (gap : Gaps μ) (hz : Separate μ A F S) (ν : Measure Y) [IsFiniteMeasure ν] :
    {i ∈ S | ¬ ((μ.restrict A).map (F i)) ⟂ₘ ν}.Countable := by
  have h : ∀ n k : ℕ, {i ∈ S ∩ compactCovering P n |
      1 / ((k:ℝ)+1) ≤ shared ((μ.restrict A).map (F i)) ν}.Countable :=
    fun n k ↦ (finite_shared c hA gap hz (by positivity) ν (isCompact_compactCovering P n)).countable
  refine (Set.countable_iUnion (fun n ↦ Set.countable_iUnion (h n))).mono ?_
  rintro i ⟨hi,hu⟩
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (shared_pos.mpr hu)
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show i ∈ ⋃ n, compactCovering P n by
    rw [iUnion_compactCovering]
    exact mem_univ i)
  exact mem_iUnion₂.mpr ⟨n,k,⟨hi,hn⟩,hk.le⟩

end Common

end RenewalWindow
end

/-! ### RenewalTranslations -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory
namespace Common

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {a : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
lemma shift_chart (A : Set X) : Chart (fun i x : X ↦ i+x) A Set.univ 1 where
  pos := one_pos
  cont _ _ := continuous_const.add continuous_id
  move _ _ _ _ _ _ := (dist_add_right _ _ _).le
  upper _ _ x _ y _ := by simp only [dist_add_left, one_mul, le_refl]
  lower _ _ x _ y _ := by simp only [dist_add_left, one_mul, le_refl]

omit [BorelSpace X] in
lemma shift_separate (μ : Measure X) (A : Set X) :
    Separate μ A (fun i x : X ↦ i+x) Set.univ := by
  intro η hη
  refine ⟨1,one_pos,fun i _ j _ _ ↦ ?_⟩
  simp [dist_add_right,hη.le]

/-- A target with arbitrary finite mass and with no smoothness assumption.
Neither the source nor the target needs to have compact support. -/
theorem translations (gap : Gaps μ) (ν : Measure X) [IsFiniteMeasure ν]
    [Measure.InnerRegularCompactLTTop ν] (ha : 0 < a) :
    {v : X | a ≤ shared (μ.map (fun x ↦ v+x)) ν}.Finite := by
  have cmp (E : Set X) : univ \ E = Eᶜ :=
    Set.ext fun x ↦ ⟨And.right,fun hx ↦ ⟨mem_univ x,hx⟩⟩
  obtain ⟨r,hr,hh⟩ := gap 1 one_pos 1 one_pos (a/4) (by positivity)
  obtain ⟨A,hA,cA,_⟩ := hh (r/2) ⟨half_pos hr,half_lt_self hr⟩
  obtain ⟨K,_,hK,hsmall⟩ := MeasurableSet.univ.exists_isCompact_diff_lt
    (measure_ne_top ν _) (ENNReal.ofReal_ne_zero_iff.mpr (half_pos ha))
  rw [cmp,ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)] at hsmall
  change ν.real Kᶜ < a/2 at hsmall
  have hT := (hK.prod hA).image (continuous_fst.sub continuous_snd)
  refine (finite_on (shift_chart A) hA gap (shift_separate μ A) (half_pos ha) ν hT).subset ?_
  intro i hi
  have f : Reaches μ ν univ (fun x ↦ i+x) a :=
    test (continuous_const.add continuous_id) (by rw [Measure.restrict_univ]; exact hi)
  refine ⟨⟨mem_univ i,?_⟩,?_⟩
  · by_contra hn
    have sub : (fun x ↦ i+x) '' A ⊆ Kᶜ := by
      rintro _ ⟨x,hx,rfl⟩ h
      exact hn ⟨(i+x,x),⟨h,hx⟩,add_sub_cancel_right i x⟩
    have b := f A (subset_univ _) hA
    rw [cmp] at b
    linarith [measureReal_mono (μ := ν) sub (measure_ne_top _ _)]
  · intro B _ hb
    have b := f B (subset_univ _) hb
    rw [cmp] at b
    have u : Bᶜ ⊆ Aᶜ ∪ (A \ B) := by
      intro x hx
      by_cases h : x ∈ A
      · exact Or.inr ⟨h,hx⟩
      exact Or.inl h
    have l : μ.real Bᶜ ≤ μ.real Aᶜ + μ.real (A \ B) :=
      (measureReal_mono u (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    linarith

end Common

end RenewalWindow
end
