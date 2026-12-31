import ReadingLimits

/-! ### DecoderTests -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {g : Ω → Z} {a : Ω → A}

/-- The law of the fine record given the visible one. -/
def posterior [StandardBorelSpace Z] [Nonempty Z] (μ : Measure Ω) [IsFiniteMeasure μ]
    (v : Ω → Y) (g : Ω → Z) : Kernel Y Z :=
  (μ.map fun x ↦ (v x, g x)).condKernel

instance [StandardBorelSpace Z] [Nonempty Z] : IsMarkovKernel (posterior μ v g) := by
  unfold posterior
  infer_instance

def average (κ : Kernel Y Z) (H : Y × Z → ℝ≥0∞) (y : Y) :=
  ∫⁻ z, H (y, z) ∂κ y

@[fun_prop] lemma measurable_average {κ : Kernel Y Z} [IsSFiniteKernel κ] {H : Y × Z → ℝ≥0∞}
    (hH : Measurable H) : Measurable (average κ H) :=
  hH.lintegral_kernel_prod_right'

theorem posterior_integral [StandardBorelSpace Z] [Nonempty Z]
    (hv : Measurable v) (hg : Measurable g)
    {H : Y × Z → ℝ≥0∞} (hH : Measurable H) {k : Y → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ x, H (v x, g x) * k (v x) ∂μ) =
      ∫⁻ x, average (posterior μ v g) H (v x) * k (v x) ∂μ := by
  let π := μ.map fun x ↦ (v x, g x)
  have hd : π = μ.map v ⊗ₘ posterior μ v g := by
    have e := Measure.disintegrate π π.condKernel
    have hπ : π.fst = μ.map v := Measure.fst_map_prodMk hg
    rw [hπ] at e
    exact e.symm
  let f := fun p : Y × Z ↦ H p * k p.1
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ x, f (v x, g x) ∂μ) = _
  unfold π at hd
  rw [← lintegral_map hf (hv.prodMk hg), hd, Measure.lintegral_compProd hf]
  rw [lintegral_map (Measurable.lintegral_kernel_prod_right' hf) hv]
  refine lintegral_congr fun x ↦ ?_
  exact lintegral_mul_const (μ := posterior μ v g (v x)) (k (v x))
    (hH.comp (measurable_prodMk_left (x := v x)))

theorem posterior_test (hv : Measurable v) (hg : Measurable g) (ha : Measurable a)
    {κ : Kernel Y Z} [IsMarkovKernel κ]
    (he : (μ.map fun x ↦ ((v x, a x), g x)) =
      (μ.map fun x ↦ (v x, a x)) ⊗ₘ κ.comap Prod.fst measurable_fst)
    {H : Y × Z → ℝ≥0∞} (hH : Measurable H)
    {k : Y × A → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ x, H (v x, g x) * k (v x, a x) ∂μ) =
      ∫⁻ x, average κ H (v x) * k (v x, a x) ∂μ := by
  let f := fun p : (Y × A) × Z ↦ H (p.1.1, p.2) * k p.1
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ x, f ((v x, a x), g x) ∂μ) = _
  rw [← lintegral_map hf ((hv.prodMk ha).prodMk hg), he, Measure.lintegral_compProd hf,
    lintegral_map (Measurable.lintegral_kernel_prod_right' hf) (hv.prodMk ha)]
  refine lintegral_congr fun x ↦ ?_
  exact lintegral_mul_const (μ := κ (v x)) (k (v x, a x))
    (hH.comp (measurable_prodMk_left (x := v x)))

/-- One can resample the fine observation given the visible observation without
affecting its joint distribution with the tested variable. No finiteness of
information is required. -/
def Sufficient [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure Ω) [IsFiniteMeasure μ] (v : Ω → Y) (g : Ω → Z) (a : Ω → A) : Prop :=
  (μ.map fun x ↦ ((v x, a x), g x)) =
    (μ.map fun x ↦ (v x, a x)) ⊗ₘ (posterior μ v g).comap Prod.fst measurable_fst

/-- Under sufficiency a test of the next letter can
be replaced by a prediction based on the visible record alone. -/
theorem predict_letter [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Z] [Nonempty Z]
    (hv : Measurable v) (hg : Measurable g) (ha : Measurable a)
    (he : Sufficient μ v g a)
    {H : Y × Z → ℝ≥0∞} (hH : Measurable H)
    {k : Y × A → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ x, H (v x, g x) * k (v x, a x) ∂μ) =
      ∫⁻ x, H (v x, g x) * average (posterior μ v a) k (v x) ∂μ := by
  have h := posterior_test hv hg ha he hH hk
  have hp := posterior_integral (μ := μ) hv ha hk
    (measurable_average (κ := posterior μ v g) hH)
  refine h.trans ?_
  rw [posterior_integral hv hg hH (measurable_average (κ := posterior μ v a) hk)]
  exact (lintegral_congr fun _ ↦ mul_comm _ _).trans
    (hp.trans (lintegral_congr fun _ ↦ mul_comm _ _))

end FlagRecovery.Decoder
end

/-! ### DecoderStep -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω X Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → X} {T : Ω → Ω} {a : Ω → A}

/-- Given the shifted sample, the law of its preceding letter depends only on
the shifted state. The equality includes preservation of the sample law. -/
def Fresh (μ : Measure Ω) (U : Ω → X) (T : Ω → Ω) (a : Ω → A) : Prop :=
  ∃ Q : Kernel X A, IsMarkovKernel Q ∧ ∃ hU : Measurable U,
    (μ.map fun x ↦ (T x, a x)) = μ ⊗ₘ Q.comap U hU

/-- One can test against any measurable function of the shifted sample. -/
theorem Fresh.transfer (h : Fresh μ U T a) (hT : Measurable T) (ha : Measurable a)
    {P : X × A → X} (hP : Measurable P) (hp : ∀ᵐ x ∂μ, U x = P (U (T x), a x))
    {H : X → ℝ≥0∞} (hH : Measurable H) {b : A → ℝ≥0∞} (hb : Measurable b) :
    ∃ F : X → ℝ≥0∞, Measurable F ∧ ∀ f : Ω → ℝ≥0∞, Measurable f →
      (∫⁻ x, H (U x) * (b (a x) * f (T x)) ∂μ) =
        ∫⁻ x, F (U x) * f x ∂μ := by
  obtain ⟨Q, hQ, hU, he⟩ := h
  let B := fun p : X × A ↦ H (P p) * b p.2
  have hB : Measurable B := by unfold B; fun_prop
  refine ⟨average Q B, measurable_average hB, ?_⟩
  intro f hf
  let G := fun p : Ω × A ↦ B (U p.1, p.2) * f p.1
  have hG : Measurable G := by unfold G; fun_prop
  trans ∫⁻ x, G (T x, a x) ∂μ
  · apply lintegral_congr_ae
    filter_upwards [hp] with x hx
    simp only [G, B, ← hx, mul_assoc]
  rw [← lintegral_map hG (hT.prodMk ha), he, Measure.lintegral_compProd hG]
  exact lintegral_congr fun x ↦ lintegral_mul_const (μ := Q (U x)) (f x)
    (hB.comp (measurable_prodMk_left (x := U x)))

/-- Conditional expectation given the full state is a function of the coarse state.
This integral formulation accommodates arbitrary nonnegative tests. -/
def Predicted (μ : Measure Ω) (v : Ω → Y) (g : Ω → Z) (f : Ω → ℝ≥0∞) : Prop :=
  ∃ k : Y → ℝ≥0∞, Measurable k ∧ ∀ H : Y × Z → ℝ≥0∞, Measurable H →
    (∫⁻ x, H (v x, g x) * f x ∂μ) = ∫⁻ x, H (v x, g x) * k (v x) ∂μ

variable {v : Ω → Y} {g : Ω → Z}

/-- A two-sided record update. Only the coarse record must be pulled back. The
forward map on the pair of records may be non-injective. -/
structure Step (μ : Measure Ω) (v : Ω → Y) (g : Ω → Z) (T : Ω → Ω) (a : Ω → A) where
  hv : Measurable v
  hg : Measurable g
  ha : Measurable a
  hT : Measurable T
  fresh : Fresh μ (fun x ↦ (v x, g x)) T a
  push : (Y × Z) × A → Y × Z
  push_measurable : Measurable push
  forward : ∀ᵐ x ∂μ, (v x, g x) = push ((v (T x), g (T x)), a x)
  pull : Y × A → Y
  pull_measurable : Measurable pull
  backward : ∀ᵐ x ∂μ, v (T x) = pull (v x, a x)

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Z] [Nonempty Z]

theorem Step.prepend (σ : Step μ v g T a)
    (he : Sufficient μ v g a)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (h : Predicted μ v g f)
    {b : A → ℝ≥0∞} (hb : Measurable b) :
    Predicted μ v g fun x ↦ b (a x) * f (T x) := by
  obtain ⟨k, hk, hp⟩ := h
  let L := fun p : Y × A ↦ b p.2 * k (σ.pull p)
  have hL : Measurable L := (hb.comp measurable_snd).mul (hk.comp σ.pull_measurable)
  refine ⟨_, measurable_average (κ := posterior μ v a) hL, ?_⟩
  intro H hH
  obtain ⟨F, hF, eq⟩ := σ.fresh.transfer σ.hT σ.ha σ.push_measurable σ.forward hH hb
  rw [eq f hf, hp F hF, ← eq (fun x ↦ k (v x)) (hk.comp σ.hv),
    ← predict_letter σ.hv σ.hg σ.ha he hH hL]
  apply lintegral_congr_ae
  filter_upwards [σ.backward] with x hx
  simp only [hx, L]

end FlagRecovery.Decoder
end

/-! ### DecoderBoxes -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {g : Ω → Z}
    {T : Ω → Ω} {a : Ω → A}

def tape (T : Ω → Ω) (a : Ω → A) (x : Ω) (n : ℕ) : A := a (T^[n] x)

lemma measurable_tape (hT : Measurable T) (ha : Measurable a) : Measurable (tape T a) :=
  measurable_pi_lambda _ fun n ↦ ha.comp (hT.iterate n)

omit [MeasurableSpace Ω] [MeasurableSpace A] in
lemma mem_box (t : ℕ → Set A) (n : ℕ) (x : Ω) :
    tape T a x ∈ (Iio (n+1)).pi t ↔
      a x ∈ t 0 ∧ tape T a (T x) ∈ (Iio n).pi (fun k ↦ t (k+1)) := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.succ_pos _), ?_⟩
    intro j hj
    simpa only [tape, Function.iterate_succ_apply] using h (j+1) (Nat.succ_lt_succ hj)
  · rintro ⟨h0, hr⟩ (_ | j) hj
    · exact h0
    · simpa only [tape, Function.iterate_succ_apply] using hr j (Nat.lt_of_succ_lt_succ hj)

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Z] [Nonempty Z]

theorem Step.box (σ : Step μ v g T a) (he : Sufficient μ v g a) (n : ℕ) {t : ℕ → Set A}
    (ht : ∀ i, MeasurableSet (t i)) :
    Predicted μ v g fun x ↦ ((Iio n).pi t).indicator 1 (tape T a x) := by
  classical
  induction n generalizing t with
  | zero =>
    refine ⟨fun _ ↦ 1, measurable_const, fun H _ ↦ ?_⟩
    apply lintegral_congr
    intro x
    simp only [Pi.one_apply, indicator_of_mem (show tape T a x ∈ (Iio 0).pi t from
      fun j hj ↦ (Nat.not_lt_zero j hj).elim)]
  | succ n ih =>
    let B := (Iio n).pi (fun i ↦ t (i+1))
    have hB : MeasurableSet B :=
      (measurableSet_pi (Set.to_countable _)).mpr (.inl fun i _ ↦ ht _)
    have hm : Measurable (fun x ↦ B.indicator (1 : (ℕ → A) → ℝ≥0∞) (tape T a x)) :=
      (measurable_one.indicator hB).comp (measurable_tape σ.hT σ.ha)
    have e := σ.prepend he hm (ih (t := fun i ↦ t (i+1)) fun i ↦ ht _)
      ((measurable_one : Measurable (1 : A → ℝ≥0∞)).indicator (ht 0))
    convert e using 1
    ext x
    by_cases h : a x ∈ t 0 <;> simp [Set.indicator, mem_box t n, h, B]

theorem Step.cylinder (σ : Step μ v g T a) (he : Sufficient μ v g a)
    {E : Set (ℕ → A)}
    (hE : E ∈ squareCylinders (fun _ : ℕ ↦ {s : Set A | MeasurableSet s})) :
    Predicted μ v g fun x ↦ E.indicator 1 (tape T a x) := by
  obtain ⟨I, t, ht, rfl⟩ := hE
  obtain ⟨b, hb⟩ := I.finite_toSet.bddAbove
  let t' := fun i ↦ if i ∈ I then t i else Set.univ
  have ht' : ∀ i, MeasurableSet (t' i) := by
    intro i
    dsimp [t']
    split
    · exact ht i (Set.mem_univ i)
    · exact MeasurableSet.univ
  have eq : (I : Set ℕ).pi t = (Iio (b+1)).pi t' := by
    ext w
    constructor
    · intro hw i _
      by_cases hi : i ∈ I
      · simpa [t', hi] using hw i hi
      · simp [t', hi]
    · intro hw i hi
      have hi' : i ∈ I := hi
      simpa [t', hi'] using hw i (Nat.lt_succ_of_le (hb hi))
  rw [eq]
  exact σ.box he _ ht'

end FlagRecovery.Decoder
end

/-! ### DecoderRectangle -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {g : Ω → Z} {w : Ω → X}

/-- Read the refinement and the test variable in the opposite order. -/
def flipLast (p : (Y × X) × Z) := ((p.1.1, p.2), p.1.2)

@[fun_prop] lemma measurable_flipLast : Measurable (flipLast (Y := Y) (X := X) (Z := Z)) :=
  by unfold flipLast; fun_prop

lemma box_mass (ρ : Measure ((Y × X) × Z)) {R : Set (Y × Z)} {E : Set X}
    (hR : MeasurableSet R) (hE : MeasurableSet E) :
    ρ.map flipLast (R ×ˢ E) =
      ∫⁻ p, R.indicator (1 : Y × Z → ℝ≥0∞) (p.1.1, p.2) * E.indicator 1 p.1.2 ∂ρ := by
  rw [Measure.map_apply measurable_flipLast (hR.prod hE),
    ← lintegral_indicator_one (measurable_flipLast (hR.prod hE))]
  apply lintegral_congr
  intro p
  have hmem : p ∈ flipLast ⁻¹' (R ×ˢ E) ↔ (p.1.1, p.2) ∈ R ∧ p.1.2 ∈ E := Iff.rfl
  classical
  by_cases h : (p.1.1, p.2) ∈ R
  · by_cases he : p.1.2 ∈ E
    · rw [indicator_of_mem (hmem.mpr ⟨h, he⟩), indicator_of_mem h, indicator_of_mem he]
      simp
    · rw [indicator_of_notMem (mt (fun hx ↦ (hmem.mp hx).2) he), indicator_of_notMem he, mul_zero]
  · rw [indicator_of_notMem (mt (fun hx ↦ (hmem.mp hx).1) h), indicator_of_notMem h, zero_mul]

variable [StandardBorelSpace Z] [Nonempty Z]

theorem Predicted.balance (hv : Measurable v) (hg : Measurable g)
    {f : Ω → ℝ≥0∞} (hp : Predicted μ v g f) {H : Y × Z → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, H (v x, g x) * f x ∂μ) =
      ∫⁻ x, average (posterior μ v g) H (v x) * f x ∂μ := by
  obtain ⟨k, hk, h⟩ := hp
  rw [h H hH, posterior_integral hv hg hH hk]
  exact (h _ ((measurable_average (κ := posterior μ v g) hH).comp measurable_fst)).symm

theorem Predicted.rectangle (hv : Measurable v) (hg : Measurable g) (hw : Measurable w)
    {R : Set (Y × Z)} {E : Set X} (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hp : Predicted μ v g fun x ↦ E.indicator 1 (w x)) :
    (μ.map fun x ↦ ((v x, w x), g x)).map flipLast (R ×ˢ E) =
      ((μ.map fun x ↦ (v x, w x)) ⊗ₘ
        (posterior μ v g).comap Prod.fst measurable_fst).map flipLast (R ×ˢ E) := by
  let H := R.indicator (1 : Y × Z → ℝ≥0∞)
  let f := E.indicator (1 : X → ℝ≥0∞)
  let G := fun p : (Y × X) × Z ↦ H (p.1.1, p.2) * f p.1.2
  have hH : Measurable H := measurable_one.indicator hR
  have hf : Measurable f := measurable_one.indicator hE
  have hG : Measurable G := by unfold G; fun_prop
  rw [box_mass _ hR hE, box_mass _ hR hE]
  change (∫⁻ p, G p ∂μ.map fun x ↦ ((v x, w x), g x)) =
    ∫⁻ p, G p ∂(μ.map fun x ↦ (v x, w x)) ⊗ₘ (posterior μ v g).comap Prod.fst measurable_fst
  rw [lintegral_map hG ((hv.prodMk hw).prodMk hg), Measure.lintegral_compProd hG,
    lintegral_map (Measurable.lintegral_kernel_prod_right' hG) (hv.prodMk hw)]
  refine (hp.balance hv hg hH).trans ?_
  refine lintegral_congr fun x ↦ ?_
  exact (lintegral_mul_const (μ := posterior μ v g (v x)) (f (w x))
    (hH.comp (measurable_prodMk_left (x := v x)))).symm

end FlagRecovery.Decoder
end

/-! ### DecoderOneStep -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {g : Ω → Z}
    {T : Ω → Ω} {a : Ω → A}

theorem ext_cylinders {ρ ν : Measure (Y × (ℕ → A))} [IsFiniteMeasure ρ]
    (h : ∀ {R : Set Y}, MeasurableSet R → ∀ {E : Set (ℕ → A)},
      E ∈ squareCylinders (fun _ : ℕ ↦ {s : Set A | MeasurableSet s}) →
        ρ (R ×ˢ E) = ν (R ×ˢ E)) :
    ρ = ν := by
  apply Measure.ext_prod
  intro R E hR hE
  let cut (π : Measure (Y × (ℕ → A))) := (π.restrict (Prod.fst ⁻¹' R)).snd
  have heq (π : Measure (Y × (ℕ → A))) {B} (hB : MeasurableSet B) :
      cut π B = π (R ×ˢ B) := by
    rw [show cut π = (π.restrict (Prod.fst ⁻¹' R)).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB), inter_comm]
    rfl
  suffices cut ρ = cut ν by rw [← heq ρ hE, ← heq ν hE, this]
  haveI : IsFiniteMeasure (cut ρ) := by unfold cut; infer_instance
  let C := squareCylinders (fun _ : ℕ ↦ {s : Set A | MeasurableSet s})
  have he (s : Set (ℕ → A)) (hs : s ∈ C) : cut ρ s = cut ν s := by
    have hm : MeasurableSet s := by
      rw [← generateFrom_squareCylinders (α := fun _ : ℕ ↦ A)]
      exact MeasurableSpace.measurableSet_generateFrom hs
    rw [heq ρ hm, heq ν hm, h hR hs]
  refine ext_of_generate_finite C generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ _ hs _ ht _ ↦ MeasurableSet.inter hs ht)
      (fun _ ↦ MeasurableSet.univ)) he (he _ ?_)
  refine ⟨∅, fun _ ↦ Set.univ, fun _ _ ↦ MeasurableSet.univ, ?_⟩
  simp

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Z] [Nonempty Z]

theorem Step.independence (σ : Step μ v g T a) (he : Sufficient μ v g a) :
    (μ.map fun x ↦ ((v x, tape T a x), g x)) =
      (μ.map fun x ↦ (v x, tape T a x)) ⊗ₘ
        (posterior μ v g).comap Prod.fst measurable_fst := by
  let ρ := μ.map fun x ↦ ((v x, tape T a x), g x)
  let ν := (μ.map fun x ↦ (v x, tape T a x)) ⊗ₘ
    (posterior μ v g).comap Prod.fst measurable_fst
  have hr : ρ.map flipLast = ν.map flipLast := by
    apply ext_cylinders
    intro R hR E hE
    have hm : MeasurableSet E := by
      rw [← generateFrom_squareCylinders (α := fun _ : ℕ ↦ A)]
      exact MeasurableSpace.measurableSet_generateFrom hE
    exact (σ.cylinder he hE).rectangle σ.hv σ.hg (measurable_tape σ.hT σ.ha) hR hm
  have h := congrArg (Measure.map
    (flipLast : (Y × Z) × (ℕ → A) → (Y × (ℕ → A)) × Z)) hr
  rw [Measure.map_map measurable_flipLast measurable_flipLast,
    Measure.map_map measurable_flipLast measurable_flipLast] at h
  change ρ.map id = ν.map id at h
  rw [Measure.map_id, Measure.map_id] at h
  exact h

/-- A single information equality decides recovery. This uses the reverse Markov
property and a pullback only for the coarse record. -/
theorem Step.recovery_iff (σ : Step μ v g T a) (hfin : info μ v a ≠ ∞)
    (hc : ∃ G : Y × (ℕ → A) → Z, Measurable G ∧ ∀ᵐ x ∂μ, G (v x, tape T a x) = g x) :
    (∃ d : Y → Z, Measurable d ∧ ∀ᵐ x ∂μ, d (v x) = g x) ↔
      refined μ v g a = info μ v a := by
  constructor
  · rintro ⟨d, hd, h⟩
    exact info_of_decoder σ.hv σ.ha σ.hg hd h
  · intro he
    exact decode_prediction σ.hv (measurable_tape σ.hT σ.ha) _
      (σ.independence ((same_info σ.hg hfin).mp he)) hc

end FlagRecovery.Decoder
end
