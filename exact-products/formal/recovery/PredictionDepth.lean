import PosteriorPolygon

/-! ### PrefixTrial -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

/-- A single prediction experiment. Alphabets and sample spaces may
change with the experiment, as may the number of observed letters. -/
structure Trial where
  Ω : Type*
  Y : Type*
  A : Type*
  Z : Type*
  [mΩ : MeasurableSpace Ω]
  [mY : MeasurableSpace Y]
  [mA : MeasurableSpace A]
  [mZ : MeasurableSpace Z]
  [bY : StandardBorelSpace Y]
  [bA : StandardBorelSpace A]
  [bZ : StandardBorelSpace Z]
  [nY : Nonempty Y]
  [nA : Nonempty A]
  [nZ : Nonempty Z]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  v : Ω → Y
  T : Ω → Ω
  a : Ω → A
  g : Ω → Z
  H : (Y × A) × Z → Z
  D : Record μ v T a
  target : Measurable g
  update : Measurable H
  equation : ∀ᵐ x ∂μ, H ((v (T x),a x),g (T x)) = g x
  finite : excess μ v a g ≠ ∞

attribute [instance] Trial.mΩ Trial.mY Trial.mA Trial.mZ Trial.bY Trial.bA Trial.bZ
  Trial.nY Trial.nA Trial.nZ Trial.prob

namespace Trial
variable (M : Trial)

def cost : ℝ≥0∞ := excess M.μ M.v M.a M.g

def together (E : Set (M.Y × (M.Z × M.Z))) :=
  dispersion M.μ M.v M.g (event E)

def view (n : ℕ) (x : M.Ω) := (M.v x,takeWord n (tape M.T M.a x))

def residual (n : ℕ) (E : Set (M.Y × (M.Z × M.Z))) :=
  dispersion M.μ (M.view n) M.g (miss (event E))

lemma pair_le (E : Set (M.Y × (M.Z × M.Z))) : M.together E ≤ 1 :=
  dispersion_le M.D.observable (trial_cap E) M.μ M.g

lemma residual_le (n : ℕ) (E : Set (M.Y × (M.Z × M.Z))) : M.residual n E ≤ 1 := by
  have ha := (measurable_takeWord n).comp (measurable_tape M.D.shift M.D.letter)
  exact dispersion_le (M.D.observable.prodMk ha)
    (fun _ ↦ tsub_le_self) M.μ M.g

def error (n : ℕ) (G : Set ((M.Y × (Fin n → M.A)) × M.Z)) :=
  (M.μ.map fun x ↦ (M.view n x, M.g x)) Gᶜ

lemma prediction (n : ℕ)
    {G : Set ((M.Y × (Fin n → M.A)) × M.Z)} (hG : MeasurableSet G)
    {E : Set (M.Y × (M.Z × M.Z))} (hE : MeasurableSet E)
    (h : ∀ y u z z', ((y,u),z) ∈ G → ((y,u),z') ∈ G → (y,z,z') ∈ E) :
    (M.residual n E).toReal ≤ (M.error n G).toReal + (M.error n G).toReal := by
  have ha := (measurable_takeWord n).comp (measurable_tape M.D.shift M.D.letter)
  have hp : M.residual n E ≤ M.error n G + M.error n G :=
    fail_le M.D.observable ha M.target hG hE h
  have hf : M.error n G ≠ ∞ := measure_ne_top _ _
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,hf⟩) hp).trans
    (ENNReal.toReal_add hf hf).le

end Trial

end FlagRecovery.Polygon
end

/-! ### PrefixLimit -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

/-- An explicit asymptotic inequality for prediction from an actual
prefix. The good sets can vary arbitrarily with the lengths and spaces. -/
theorem prefix_limit (M : ℕ → Trial) (n : ℕ → ℕ)
    (E : ∀ j, Set ((M j).Y × ((M j).Z × (M j).Z)))
    (G : ∀ j, Set (((M j).Y × (Fin (n j) → (M j).A)) × (M j).Z))
    (hE : ∀ j, MeasurableSet (E j)) (hG : ∀ j, MeasurableSet (G j))
    (h : ∀ j y u z z', ((y,u),z) ∈ G j → ((y,u),z') ∈ G j → (y,z,z') ∈ E j)
    (he : Tendsto (fun j ↦ ((M j).error (n j) (G j)).toReal) atTop (𝓝 0))
    {H : ℝ} (hi : ∀ u : ℝ, H < u → ∀ᶠ j in atTop, n j * (M j).cost.toReal ≤ u)
    (k : ℕ) (hk : 0 < k) :
    log k + tariff k / k ≤ H + tariff k *
      liminf (fun j ↦ ((M j).together (E j)).toReal) atTop := by
  let e := fun j ↦ (M j).residual (n j) (E j)
  have hzero : Tendsto (fun j ↦ (e j).toReal) atTop (𝓝 0) := by
    have hb := he.add he
    rw [add_zero] at hb
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun j ↦ (M j).prediction (n j) (hG j) (hE j) (h j)) hb
  refine lower_limit (I := fun j ↦ n j • (M j).cost) ?_ (fun j ↦ (M j).pair_le (E j))
    (fun j ↦ (M j).residual_le (n j) (E j)) ?_ ?_ hzero k hk
  · intro j
    change n j • (M j).cost ≠ ∞
    rw [nsmul_eq_mul]
    exact ENNReal.mul_ne_top (by finiteness) (M j).finite
  · intro j P N hn
    exact prefix_polygon (M j).D (M j).target (M j).update (M j).equation
      (measurable_event (hE j)) (trial_cap _) (n j) P N hn
  intro u hu
  simpa only [nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast] using hi u hu

end FlagRecovery.Polygon
end

/-! ### PrefixDepth -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

/-- A distance or other measurable test statistic. Only the diameter
of the predicted fibre is required. No centre needs to be selected. -/
def predicted (M : ℕ → Trial) (d : ∀ j, (M j).Z × (M j).Z → ℝ) (γ : ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → β < γ → ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    ∃ G : ∀ j, Set (((M j).Y × (Fin (n j) → (M j).A)) × (M j).Z),
      (∀ j, MeasurableSet (G j)) ∧
      (∀ j y u z z', ((y,u),z) ∈ G j → ((y,u),z') ∈ G j →
        d j (z,z') ≤ exp (-β * n j)) ∧
      Tendsto (fun j ↦ ((M j).error (n j) (G j)).toReal) atTop (𝓝 0)

def atScale (M : Trial) (d : M.Z × M.Z → ℝ) (t : ℝ) :=
  {p : M.Y × (M.Z × M.Z) | d p.2 ≤ exp (-(t / M.cost.toReal))}

lemma quantize (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) (hl : Tendsto u atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    let n := fun j ↦ ⌈a / u j⌉₊
    Tendsto n atTop atTop ∧
    ∀ v : ℝ, a < v → ∀ᶠ j in atTop, n j * u j ≤ v := by
  constructor
  · apply tendsto_nat_ceil_atTop.comp
      (show Tendsto (fun j ↦ a / u j) atTop atTop from ?_)
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(hl.const_mul b).eventually (gt_mem_nhds
      (show b * 0 < a by simpa using ha))] with i hi
    exact (le_div_iff₀ (hu i)).mpr hi.le
  intro v hv
  filter_upwards [hl.eventually (gt_mem_nhds (sub_pos.mpr hv))] with i hi
  have e := mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (div_pos ha (hu i)).le) (hu i)
  rw [add_mul, div_mul_cancel₀ _ (hu i).ne', one_mul] at e
  exact (e.trans_le (by linarith)).le

/-- Each supporting line of the sharp depth bound, for varying
alphabets, target spaces, records and driving laws. -/
theorem depth (M : ℕ → Trial) (d : ∀ j, (M j).Z × (M j).Z → ℝ)
    (hd : ∀ j, Measurable (d j))
    (hδ : ∀ j, 0 < (M j).cost.toReal)
    (hl : Tendsto (fun j ↦ (M j).cost.toReal) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ) (h : predicted M d γ)
    {t : ℝ} (ht : 0 < t) (k : ℕ) (hk : 0 < k) :
    log k + tariff k / k ≤ t / γ + tariff k *
      liminf (fun j ↦ ((M j).together (atScale (M j) (d j) t)).toReal) atTop := by
  let E := fun j ↦ atScale (M j) (d j) t
  have hE : ∀ j, MeasurableSet (E j) := fun j ↦
    measurableSet_le ((hd j).comp measurable_snd) measurable_const
  apply sub_le_iff_le_add.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro a ha
  have hp := (div_pos ht hγ).trans ha
  let n := fun j ↦ ⌈a / (M j).cost.toReal⌉₊
  obtain ⟨hn,hb⟩ := quantize _ hδ hl hp
  have hx : t/a < γ := (div_lt_iff₀ hp).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hγ).mp ha)
  obtain ⟨G,hG,he,herr⟩ := h _ (div_pos ht hp) hx n hn
  apply sub_le_iff_le_add.mpr
  refine prefix_limit M n E G hE hG ?_ herr hb k hk
  intro j y u z w hz hw
  apply (he j y u z w hz hw).trans
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_le_neg_iff]
  have e := mul_le_mul_of_nonneg_left (Nat.le_ceil (a / (M j).cost.toReal))
    (div_pos ht hp).le
  exact le_trans (le_of_eq (by field_simp)) e

end FlagRecovery.Polygon
end
