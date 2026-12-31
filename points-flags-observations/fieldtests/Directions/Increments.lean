import Directions.Codes
import Directions.Equilibrium
import Directions.Families

/-! # A conditional entropy gap without finite coarse entropy -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Directions
open LocalTest.Masked.FirstCut

section Earn

variable {Y W C F : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
    [MeasurableSpace F] [Countable F] [MeasurableSingletonClass F]
    {μ : Measure Y} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {P : Measure (W × Y)} [IsProbabilityMeasure P]
    {c : Y → C} {f : Y → F} {b : W × Y → ℝ} {t : W × Y → C}

omit [IsProbabilityMeasure P] in
theorem tail_positive (hc : Measurable c) (ht : Measurable t)
    (he : P.map t = μ.map c) : ∀ᵐ p ∂P, 0 < μ.real (fibre c (t p)) := by
  apply ae_of_ae_map ht.aemeasurable (p := fun z ↦ 0 < μ.real (fibre c z))
  rw [he,ae_map_iff hc.aemeasurable (Set.to_countable _).measurableSet]
  exact sampled_pos μ c

/-- A stationary comparison for every integrable lower bound of the
fine surprise given the output cell. Only the law of the input label
is used. The letter alphabet need not be discrete. -/
theorem earned (hc : Measurable c) (hf : Measurable f) (ht : Measurable t)
    (hy : P.map Prod.snd = μ) (he : P.map t = μ.map c)
    (hkl : klDiv P (ν.prod μ) ≠ ∞)
    (hb : Measurable b) (hi : Integrable b P)
    (hk : ∀ᵐ w ∂ν, ∀ z : C, codeSum μ f (fun y ↦ b (w,y)) {y | t (w,y) = z} ≤ 1)
    {a : Y → ℝ} (ha : Measurable a) (hI : Integrable a μ)
    (h : ∀ᵐ y ∂μ, a y ≤ cost μ f (f y) - cost μ c (c y)) :
    ∫ y, a y ∂μ ≤ (klDiv P (ν.prod μ)).toReal + ∫ p, b p ∂P := by
  have hl := measurable_of_countable (cost μ c)
  have h₁ := hl.comp ht
  have h₂ := (hl.comp hc).comp (show Measurable (@Prod.snd W Y) from measurable_snd)
  have hd : P.map (cost μ c ∘ t) = P.map ((cost μ c ∘ c) ∘ Prod.snd) := by
    rw [← Measure.map_map hl ht,← Measure.map_map (hl.comp hc) measurable_snd,he,hy,
      Measure.map_map hl hc]
  have hu : Integrable (a ∘ Prod.snd) P :=
    (show Integrable a (P.map Prod.snd) by rwa [hy]).comp_measurable measurable_snd
  have hl' : ∀ᵐ p ∂P, mass (a p.2 - b p + cost μ c (c p.2) - cost μ c (t p)) ≤
      predicted μ c f t b p := by
    have hh : ∀ᵐ y ∂P.map Prod.snd, a y ≤ cost μ f (f y) - cost μ c (c y) := by
      rwa [hy]
    filter_upwards [tail_positive hc ht he,ae_of_ae_map measurable_snd.aemeasurable hh]
      with p hp hr
    rw [predicted,← exact_weight hp,mass_mul]
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    linarith only [hr]
  have hq := equilibrium hkl h₁ h₂ hd (fun _ ↦ cost_nonneg _ _ _)
    (fun _ ↦ cost_nonneg _ _ _) ((ha.comp measurable_snd).sub hb)
    (hu.sub hi) (predicted_m hf ht hb) hl' (kraft hc hf ht hb hk)
  rw [integral_sub hu hi] at hq
  have hx := integral_map (μ := P) measurable_snd.aemeasurable ha.aestronglyMeasurable
  rw [hy] at hx
  rw [hx]
  exact sub_le_iff_le_add.mp hq

end Earn

section Pick

variable {Y C A : Type*} [MeasurableSpace Y] [MeasurableSpace C]
    [MeasurableSpace A] [MeasurableSingletonClass C] [MeasurableSingletonClass A]
    {μ : Measure Y} [IsProbabilityMeasure μ] {c : Y → C} {f : Y → A} {r : ℝ}

/-- Joint labels make it unnecessary to assume that the fine partition
is a literal refinement. -/
def pair (c : Y → C) (f : Y → A) (y : Y) := (c y,f y)

def atom (c : Y → C) (f : Y → A) (z : C) (i : A) := fibre (pair c f) (z,i)

lemma atom_m (hc : Measurable c) (hf : Measurable f) (z : C) (i : A) :
    MeasurableSet (atom c f z i) := fibres_m (hc.prodMk hf) (z,i)

def substantial (μ : Measure Y) (c : Y → C) (f : Y → A) (r : ℝ) (z : C) : Set A :=
  {i | 0 < μ.real (fibre c z) ∧ μ.real (fibre c z) ≤ exp r * μ.real (atom c f z i)}

theorem substantial_bound (hc : Measurable c) (hf : Measurable f) (z : C)
    {S : Finset A} (hS : (S : Set A) ⊆ substantial μ c f r z) :
    (S.card : ℝ) ≤ exp r := by
  rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  have hp := (hS hi).1
  have hd : (↑S : Set A).PairwiseDisjoint (atom c f z) := by
    intro a _ b _ hab
    exact fibres_disjoint (pair c f) (show (z,a) ≠ (z,b) from fun h ↦ hab (congrArg Prod.snd h))
  have hh : ⋃ a ∈ S, atom c f z a ⊆ fibre c z := by
    intro y hy
    obtain ⟨_,_,ha⟩ := mem_iUnion₂.mp hy
    exact congrArg Prod.fst (show pair c f y = _ from ha)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ _i ∈ S, μ.real (fibre c z) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ S, exp r * μ.real (atom c f z a) :=
      Finset.sum_le_sum fun _ ha ↦ (hS ha).2
    _ ≤ _ := by
      rw [← Finset.mul_sum,← measureReal_biUnion_finset hd (fun a _ ↦ atom_m hc hf z a)]
      exact mul_le_mul_of_nonneg_left (measureReal_mono hh) (exp_pos _).le

theorem choose_atoms (μ : Measure Y) [IsProbabilityMeasure μ]
    (hc : Measurable c) (hf : Measurable f) (r : ℝ) (z : C) :
    ∃ S : Finset A, (S.card : ℝ) ≤ exp r ∧ (S : Set A) = substantial μ c f r z := by
  have h : (substantial μ c f r z).Finite := by
    by_contra hi
    obtain ⟨n,hn⟩ := exists_nat_gt (exp r)
    obtain ⟨S,hs,he⟩ := Set.Infinite.exists_subset_card_eq hi n
    exact hn.not_ge (he ▸ substantial_bound hc hf z hs)
  have he := h.coe_toFinset
  exact ⟨_,substantial_bound hc hf z he.subset,he⟩

end Pick

section Keep

variable {Y C A : Type*} [MeasurableSpace Y] [MeasurableSpace C]
    [MeasurableSpace A] [MeasurableSingletonClass C] [MeasurableSingletonClass A]
    {μ : Measure Y} [IsProbabilityMeasure μ] {c : Y → C} {f : Y → A} {r : ℝ}

variable [Countable C] [Countable A] {S : C → Finset A}

def occupied (c : Y → C) (f : Y → A) (S : C → Finset A) :=
  ⋃ z, cells (atom c f z) (S z)

omit [Countable A] in
lemma occupied_m (hc : Measurable c) (hf : Measurable f) (S : C → Finset A) :
    MeasurableSet (occupied c f S) :=
  MeasurableSet.iUnion fun z ↦ cells_m (atom_m hc hf z) _

omit [MeasurableSpace C] [MeasurableSpace A] [MeasurableSingletonClass C] [MeasurableSingletonClass A] in
/-- Every point outside the selected union costs at least r in
conditional surprise. This is evaluated before choosing directions. -/
theorem missed_cost (hS : ∀ z, (S z : Set A) = substantial μ c f r z) :
    ∀ᵐ y ∂μ, ((occupied c f S)ᶜ).indicator (fun _ ↦ r) y ≤
      cost μ (pair c f) (pair c f y) - cost μ c (c y) := by
  filter_upwards [sampled_pos μ c,sampled_pos μ (pair c f)] with y hc hf
  have hs : μ.real (fibre (pair c f) (pair c f y)) ≤ μ.real (fibre c (c y)) :=
    measureReal_mono (fun _ h ↦ congrArg Prod.fst (show pair c f _ = pair c f y from h))
  by_cases hy : y ∈ occupied c f S
  · rw [indicator_of_notMem (show y ∉ (occupied c f S)ᶜ from not_not.mpr hy)]
    unfold cost
    exact sub_nonneg.mpr (neg_le_neg (log_le_log hf hs))
  rw [indicator_of_mem (show y ∈ (occupied c f S)ᶜ from hy)]
  have h : exp r * μ.real (fibre (pair c f) (pair c f y)) < μ.real (fibre c (c y)) := by
    by_contra! he
    apply hy
    apply mem_iUnion.mpr
    refine ⟨c y,mem_iUnion₂.mpr ⟨f y,?_,rfl⟩⟩
    change f y ∈ (S (c y) : Set A)
    rw [hS]
    exact ⟨hc,he⟩
  have ht := log_lt_log (mul_pos (exp_pos _) hf) h
  rw [log_mul (exp_pos _).ne' hf.ne',log_exp] at ht
  unfold cost
  linarith only [ht]

end Keep

section Mean

variable {Y W C A : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    {μ : Measure Y} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {P : Measure (W × Y)} [IsProbabilityMeasure P]
    {c : Y → C} {f : Y → A} {b : W × Y → ℝ} {t : W × Y → C}

/-- Nonnegative integral of the conditional surprise in nats. All
labels are countable. The positive part also sets the value on null
atoms, where the choice of a real logarithm is immaterial. -/
def increment (μ : Measure Y) (c : Y → C) (f : Y → A) :=
  ∫⁻ y, ENNReal.ofReal (cost μ (pair c f) (pair c f y) - cost μ c (c y)) ∂μ

/-- The entire fine entropy conditional on the coarse cell is finite
and has this upper bound, even for a coarse cell of infinite entropy. -/
theorem increment_bound (hc : Measurable c) (hf : Measurable f) (ht : Measurable t)
    (hy : P.map Prod.snd = μ) (he : P.map t = μ.map c)
    (hkl : klDiv P (ν.prod μ) ≠ ∞)
    (hb : Measurable b) (hi : Integrable b P)
    (hk : ∀ᵐ w ∂ν, ∀ z : C,
      codeSum μ (pair c f) (fun y ↦ b (w,y)) {y | t (w,y) = z} ≤ 1) :
    increment μ c f ≤ ENNReal.ofReal ((klDiv P (ν.prod μ)).toReal + ∫ p, b p ∂P) := by
  let a := fun y ↦ cost μ (pair c f) (pair c f y) - cost μ c (c y)
  let g := fun (n : ℕ) y ↦ min (max 0 (a y)) (n:ℝ)
  have hm : Measurable (pair c f) := hc.prodMk hf
  have ha : Measurable a := ((measurable_of_countable (cost μ (pair c f))).comp hm).sub
    ((measurable_of_countable (cost μ c)).comp hc)
  have hg (n : ℕ) : Measurable (g n) := (measurable_const.max ha).min measurable_const
  have hpos (n : ℕ) (y : Y) : 0 ≤ g n y :=
    le_min (le_max_left _ _) (Nat.cast_nonneg _)
  have hint (n : ℕ) : Integrable (g n) μ := by
    refine (integrable_const (μ := μ) (n:ℝ)).mono' (hg n).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (hpos n y)]
    exact min_le_right _ _
  have hge (n : ℕ) : ∀ᵐ y ∂μ, g n y ≤ a y := by
    filter_upwards [sampled_pos μ (pair c f)] with y hp
    have ht' : μ.real (fibre (pair c f) (pair c f y)) ≤ μ.real (fibre c (c y)) :=
      measureReal_mono (fun _ h ↦ congrArg Prod.fst (show pair c f _ = pair c f y from h))
    have h0 : 0 ≤ a y := sub_nonneg.mpr (neg_le_neg (log_le_log hp ht'))
    exact (min_le_left _ _).trans_eq (max_eq_right h0)
  let F := fun n y ↦ ENNReal.ofReal (g n y)
  have hmono : Monotone F := fun _ _ h y ↦
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h))
  calc
    _ ≤ ∫⁻ y, ⨆ n, F n y ∂μ := by
      apply lintegral_mono
      intro y
      obtain ⟨n,hn⟩ := exists_nat_gt (a y)
      exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min (le_max_right _ _) hn.le))
    _ ≤ _ := by
      rw [lintegral_iSup (fun n ↦ (hg n).ennreal_ofReal) hmono]
      apply iSup_le
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hint n)
        (Filter.Eventually.of_forall (hpos n))]
      apply ENNReal.ofReal_le_ofReal
      exact earned hc hm ht hy he hkl hb hi hk (hg n) (hint n) (hge n)

end Mean

section Lower

variable {Y C A : Type*} [MeasurableSpace Y] [MeasurableSpace C]
    [MeasurableSpace A] [MeasurableSingletonClass C] [MeasurableSingletonClass A]
    {μ : Measure Y} [IsProbabilityMeasure μ] {c : Y → C} {f : Y → A} {r : ℝ}

variable [Countable C] [Countable A]

/-- The number of substantial labels is controlled cell by cell.
Their total mass is controlled by the conditional entropy increment. -/
theorem occupied_lower (hc : Measurable c) (hf : Measurable f) (hr : 0 < r)
    {D : ℝ} (hd : 0 ≤ D) (h : increment μ c f ≤ ENNReal.ofReal D) :
    ∃ S : C → Finset A, (∀ z, ((S z).card : ℝ) ≤ exp r) ∧
      μ.real (occupied c f S)ᶜ * r ≤ D := by
  choose S hS hh using choose_atoms μ hc hf r
  have hm := (occupied_m hc hf S).compl
  let a := ((occupied c f S)ᶜ).indicator (fun _ ↦ r)
  have hi : Integrable a μ := (integrable_const _).indicator hm
  have hp : (0 : Y → ℝ) ≤ᶠ[ae μ] a := by
    filter_upwards with y
    exact Set.indicator_nonneg (fun _ _ ↦ hr.le) _
  refine ⟨S,hS,?_⟩
  rw [← smul_eq_mul,← integral_indicator_const r hm]
  apply (ENNReal.ofReal_le_ofReal_iff hd).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi hp]
  apply le_trans _ h
  unfold increment
  apply lintegral_mono_ae
  filter_upwards [missed_cost hh] with y hy
  exact ENNReal.ofReal_le_ofReal hy

end Lower

end LocalTest.Masked.Directions
end
