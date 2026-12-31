import Masked.Bounds
import Masked.Precision

/-! # Actual supports, local charts and the large length estimate -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked

section Candidates

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

open scoped Classical
variable {A M D G : Type*} {n : ℕ} [Monoid G]
    {E : Set A} {x : A} {L : A → G} {d : (Fin n → A) → D}

def Possible (L : A → G) (E : Set A) (x : A) (d : (Fin n → A) → D)
    (b : Bundle A M D n) (g : G) : Prop :=
  ∃ w : Fin n → A, blank E x ∘ w = b.2.1 ∧ d w = b.2.2 ∧ position L w = g

def fill (x : A) (f : Fin n → ↥E) (a : Fin n → A) (i : Fin n) :=
  if a i = x then (f i).val else a i

theorem filled (hx : x ∈ E) (w : Fin n → A) :
    ∃ f : Fin n → ↥E, fill x f (blank E x ∘ w) = w := by
  let f := fun i => if h : w i ∈ E then (⟨w i,h⟩ : ↥E) else ⟨x,hx⟩
  refine ⟨f,?_⟩
  funext i
  by_cases h : w i ∈ E
  · simp [fill,f,blank,h]
  have e : w i ≠ x := fun he => h (he.symm ▸ hx)
  simp [fill,blank,h,e]

theorem possible_finite (hf : E.Finite) (hx : x ∈ E) (b : Bundle A M D n) :
    {g | Possible L E x d b g}.Finite := by
  haveI := hf.fintype
  apply (Set.finite_range (fun f : Fin n → ↥E => position L (fill x f b.2.1))).subset
  rintro g ⟨w,he,_,rfl⟩
  obtain ⟨f,hf⟩ := filled hx w
  exact ⟨f,by simp only [← he,hf]⟩

variable [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace M]
    [MeasurableSpace D] [StandardBorelSpace D] [MeasurableSpace G]
    [StandardBorelSpace G] [MeasurableMul₂ G]

theorem standard_equal {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [StandardBorelSpace V] {f g : U → V} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {u | f u = g u} := by
  have e := measurableEmbedding_embeddingReal V
  have h := measurableSet_eq_fun (e.measurable.comp hf) (e.measurable.comp hg)
  simpa only [Function.comp_apply,e.injective.eq_iff] using h

theorem measurable_blank (hf : E.Finite) (x : A) : Measurable (blank E x) :=
  Measurable.ite hf.measurableSet measurable_const measurable_id

theorem measurable_fill (x : A) (f : Fin n → ↥E) : Measurable (fill x f) := by
  apply measurable_pi_lambda
  intro i
  exact Measurable.ite (standard_equal (measurable_pi_apply i) measurable_const)
    measurable_const (measurable_pi_apply i)

/-- Exact graph of all compatible products, including the coarse code. -/
theorem measurable_possible (hL : Measurable L) (hd : Measurable d)
    (hf : E.Finite) (hx : x ∈ E) :
    MeasurableSet {z : Bundle A M D n × G | Possible L E x d z.1 z.2} := by
  haveI := hf.fintype
  let F := fun (f : Fin n → ↥E) (z : Bundle A M D n × G) => fill x f z.1.2.1
  have h (f) : Measurable (F f) := (measurable_fill x f).comp measurable_fst.snd.fst
  let S := fun f => {z : Bundle A M D n × G |
    blank E x ∘ F f z = z.1.2.1 ∧ d (F f z) = z.1.2.2 ∧ position L (F f z) = z.2}
  have hs (f) : MeasurableSet (S f) := by
    have ht : Measurable (fun w : Fin n → A => blank E x ∘ w) :=
      measurable_pi_lambda _ fun i => (measurable_blank hf x).comp (measurable_pi_apply i)
    exact (standard_equal (ht.comp (h f)) measurable_fst.snd.fst).inter
      ((standard_equal (hd.comp (h f)) measurable_fst.snd.snd).inter
        (standard_equal ((measurable_position hL n).comp (h f)) measurable_snd))
  convert MeasurableSet.iUnion hs using 1
  ext z
  constructor
  · rintro ⟨w,he,hy,hg⟩
    obtain ⟨f,hf⟩ := filled hx w
    have hw : F f z = w := by unfold F; rw [← he,hf]
    apply mem_iUnion.mpr
    exact ⟨f,by simp only [S,mem_setOf_eq,hw]; exact ⟨he,hy,hg⟩⟩
  intro hh
  obtain ⟨f,hh⟩ := mem_iUnion.mp hh
  exact ⟨F f z,hh⟩

end Candidates

section Support

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

open scoped Classical
variable {A M D G : Type*} {n : ℕ} [Monoid G]
    {E : Set A} {x : A} {L : A → G} {d : (Fin n → A) → D}

variable [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace M]
    [MeasurableSpace D] [StandardBorelSpace D] [MeasurableSpace G]
    [StandardBorelSpace G] [MeasurableMul₂ G]


theorem trim {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Set X} (hf : S.Finite) (hs : ∀ᵐ x ∂μ, x ∈ S) :
    ∃ P : Finset X, P.Nonempty ∧ (∀ x ∈ P, x ∈ S) ∧ Points μ P := by
  have h : ∀ᵐ x ∂μ, ∀ y ∈ S, x = y → 0 < μ {y} := by
    rw [ae_ball_iff hf.countable]
    intro y _
    by_cases hp : 0 < μ {y}
    · exact ae_of_all _ (fun _ _ => hp)
    apply ae_iff.mpr
    apply measure_mono_null _ (nonpos_iff_eq_zero.mp (not_lt.mp hp))
    intro x hx
    by_contra he
    exact hx (fun hxy => (he hxy).elim)
  let P := hf.toFinset.filter fun x => 0 < μ {x}
  have mem (x) : x ∈ P ↔ x ∈ S ∧ 0 < μ {x} := by simp only [P,Finset.mem_filter,hf.mem_toFinset]
  have full : ∀ᵐ x ∂μ, x ∈ P := by
    filter_upwards [hs,h] with x hx he using (mem x).mpr ⟨hx,he _ hx rfl⟩
  exact ⟨P,full.exists,fun x hx => ((mem x).mp hx).1,full,fun x hx => ((mem x).mp hx).2⟩

/-- Removing zero atoms is legitimate simultaneously over almost all
reports, even for an uncountable alphabet and non-discrete codes. -/
theorem support (p : Measure A) [IsProbabilityMeasure p] {m : A → M}
    (hL : Measurable L) (hm : Measurable m) (hd : Measurable d) (hf : E.Finite) (hx : x ∈ E) :
    let c := evidence m (blank E x) d
    ∀ᵐ b ∂(iid p).map c, ∃ P : Finset G, P.Nonempty ∧ (∀ g ∈ P, Possible L E x d b g) ∧
      Points (posterior (iid p) c (productAt L n) b) P := by
  let c := evidence m (blank E x) d
  have hc := measurable_evidence hm (measurable_blank hf x) hd
  have ha := measurable_productAt hL n
  have h : ∀ᵐ z ∂(iid p).map c ⊗ₘ posterior (iid p) c (productAt L n),
      Possible L E x d z.1 z.2 := by
    rw [← joint_posterior ha,
      ae_map_iff (hc.prodMk ha).aemeasurable (measurable_possible hL hd hf hx)]
    exact ae_of_all _ fun w => ⟨takeWord n w,rfl,rfl,rfl⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with b hb
  exact trim (possible_finite hf hx b) hb

end Support

section Allowance

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

open Scale
variable {A M D : Type*} {E F : Set A} {x : A} {n : ℕ}

def exceptions (F : Set A) (b : Bundle A M D n) := ∑ i, outside F (b.2.1 i)

theorem exceptions_le (F : Set A) (b : Bundle A M D n) : exceptions F b ≤ n := by
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n)) (fun i => outside F (b.2.1 i)) 1
    (by intro i _; by_cases e : b.2.1 i ∈ F <;> simp [outside,e])
  simpa [exceptions] using h

theorem exceptions_eq (hs : E ⊆ F) (hx : x ∈ E) (m : A → M) (d : (Fin n → A) → D)
    (w : ℕ → A) :
    exceptions F (evidence m (blank E x) d w) = rare F n w := by
  apply Finset.sum_congr rfl
  intro i _
  change outside F (blank E x (w i)) = outside F (w i)
  by_cases h : w i ∈ E
  · simp [blank,h,outside,hs h,hs hx]
  simp [blank,h]

def allowance (F : Set A) (c q : ℕ) (b : Bundle A M D n) : ℝ≥0∞ :=
  price c q n (exceptions F b)

variable [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace D]
    (p : Measure A) [IsProbabilityMeasure p]

theorem mean_allowance (hF : MeasurableSet F) (hs : E ⊆ F) (hx : x ∈ E) (m : A → M)
    (d : (Fin n → A) → D) (c q : ℕ) :
    (∫⁻ b, allowance F c q b ∂(iid p).map (evidence m (blank E x) d))
      ≤ ENNReal.ofReal (average p F c q n) := by
  apply (lintegral_map_le _ _).trans
  simp only [allowance,exceptions_eq hs hx]
  exact (expected p hF c q n).le

theorem discounted (hF : MeasurableSet F) (hs : E ⊆ F) (hx : x ∈ E) (m : A → M)
    (d : (Fin n → A) → D) {c q l : ℕ}
    (h : average p F c q n ≤ exp l) :
    ENNReal.ofReal (exp (-(l:ℝ))) * (∫⁻ b, allowance F c q b ∂(iid p).map (evidence m (blank E x) d))
      ≤ 1 := by
  apply (mul_le_mul_right ((mean_allowance p hF hs hx m d c q).trans
    (ENNReal.ofReal_le_ofReal h)) _).trans
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,neg_add_cancel,exp_zero,ENNReal.ofReal_one]

end Allowance

section Chart

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {t : A → A} {n k : ℕ} {d : (Fin n → A) → D}

open Scale
variable {E F : Set A} {x : A} {u : Parameters} {l c q : ℕ}

/-- Local tests written directly with transition probabilities. -/
def Tests {X Z : Type*} [MeasurableSpace Z] (V : X → Measure Z) (P : Finset X)
    (dist : X → X → ℝ) (u : Parameters) (l : ℕ) : Prop :=
  ∀ j : ℕ, ∀ g ∈ P, ∀ i : ℕ, u.first ≤ i → i ≤ l →
    ∃ S : Set Z, MeasurableSet S ∧
      (∀ y ∈ P, 2^j * dist g y ≤ 1/(2:ℝ)^i → u.b ≤ (V y).real S) ∧
      (∀ y ∈ P, (2:ℝ)^(-(u.τ*i)) ≤ 2^j * dist g y → 2^j * dist g y ≤ 1 →
         (V y).real S ≤ (2:ℝ)^(-(u.γ*i)))

abbrev row (p : Measure A) [IsProbabilityMeasure p] (G : Type*) [Group G]
    [MeasurableSpace G] [MulAction G Y] [MeasurableSMul₂ G Y]
    (hv : Measurable v) (k : ℕ) :=
  law (iid p) (measurable_channel (G := G) hv (measurable_takeWord k))

def Chart (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (E : Set A) (x : A) (d : (Fin n → A) → D) (hv : Measurable v)
    (u : Parameters) (k l : ℕ) (F : Set A) (c q : ℕ) : Prop :=
  ∀ᵐ b ∂(iid p).map (evidence m (blank E x) d),
    ∀ P : Finset G, P.Nonempty → (∀ g ∈ P, Possible L E x d b g) →
      ∃ J : Frame G, J.base = P ∧ J.Doubling u.D ∧
        Capacity J c q n (exceptions F b) ∧ Tests (row p G hv k) P J.dist u l

omit [Nonempty A] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [Nonempty D] [StandardBorelSpace Y] [Nonempty Y] [MeasurableInv G] in
theorem Chart.trials {hv : Measurable v} (h : Chart p L m E x d hv u k l F c q)
    (hL : Measurable L) (hm : Measurable m) (hd : Measurable d)
    (hf : E.Finite) (hx : x ∈ E) :
    trials p L m (blank E x) d hv u k l (allowance F c q) := by
  filter_upwards [support p hL hm hd hf hx,h] with b hb ht
  obtain ⟨P,hp,hg,hP⟩ := hb
  obtain ⟨J,rfl,hD,hC,hT⟩ := ht P hp hg
  refine ⟨J,hP,hD,?_,?_⟩
  · intro j _ g hgj i hi hli
    exact hT j g hgj i hi hli
  have he := hC.mean (exceptions_le F b)
    (hP.normalized (fun g => row p G hv k g))
  apply (ENNReal.ofReal_le_ofReal he).trans
  rw [ENNReal.ofReal_natCast]
  exact le_rfl

end Chart

section Codes

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {t : A → A} {n k : ℕ} {d : (Fin n → A) → D}

open Scale
variable {E F : Set A} {x : A} {u : Parameters} {l c q : ℕ}

variable {s δ : ℝ} {hv : Measurable v}

structure Coarse (p : Measure A) [IsProbabilityMeasure p] (m : A → M)
    (d : (Fin n → A) → D) (v : (ℕ → A) → Y) (s δ : ℝ) (k : ℕ) : Prop where
  measurable : Measurable d
  upper : entropy (iid p) (marks m) (d ∘ takeWord n) ≤ n • ENNReal.ofReal s + n • ENNReal.ofReal δ
  lower : n • ENNReal.ofReal s ≤ excess (iid p) (marks m) (d ∘ takeWord n) v + n • ENNReal.ofReal δ
  length : (k:ℝ) ≤ n * δ

/-- A fixed number q is charged per outlying letter. c may depend
arbitrarily on the finite core. Codes and horizons need not work
for simultaneous choices of the precision sequence. -/
def Codes (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (E : Set A) (x : A) (hv : Measurable v) (s : ℝ) (u : Parameters) : Prop :=
  ∃ (c : Set A → ℕ) (q : ℕ), ∀ l : ℕ → ℕ, Slow l → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ F : Set A, F.Finite → E ⊆ F →
      ∃ (k : ℕ) (d : (Fin n → A) → ℕ), Coarse p m d v s δ k ∧
        Chart p L m E x d hv u k (l n) F (c F) q

omit [Nonempty A] [StandardBorelSpace M] [Nonempty M] [Subsingleton M] [MeasurableInv G] in
theorem Codes.realise (codes : Codes p L m E x hv s u)
    (hc : ∃ T : Set A, T.Countable ∧ ∀ᵐ a ∂p, a ∈ T)
    (hL : Measurable L) (hm : Measurable m) (hf : E.Finite) (hx : x ∈ E)
    (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ (k j : ℕ) (d : (Fin n → A) → ℕ) (B : Bundle A M ℕ n → ℝ≥0∞),
      u.threshold ≤ j ∧ Fit p L m (blank E x) d hv u s δ k j B ∧
      ENNReal.ofReal (exp (-(j:ℝ))) * (∫⁻ b, B b ∂(iid p).map (evidence m (blank E x) d))
        ≤ n • ENNReal.ofReal δ := by
  obtain ⟨c,q,hr⟩ := codes
  obtain ⟨l,hl,hb⟩ := choose_length p hc hf c q
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/δ))
  filter_upwards [hr l hl δ hδ,hl.1.eventually (eventually_ge_atTop u.threshold),hn]
    with n ho hn' hn''
  obtain ⟨F,hF,hE,he⟩ := hb n
  obtain ⟨k,d,hc',ht⟩ := ho F hF hE
  refine ⟨k,l n,d,allowance F (c F) q,hn',⟨hc'.measurable,hc'.upper,hc'.lower,hc'.length,
    ht.trials hL hm hc'.measurable hf hx⟩,?_⟩
  apply (discounted p hF.measurableSet hE hx m d he).trans
  rw [← ENNReal.ofReal_nsmul,nsmul_eq_mul,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hδ).mp hn'')

end Codes

section Application

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]

variable {E : Set A} {x : A} {u : Parameters} {s : ℝ}

/-- All sufficiently large lengths, for each fixed mask and accuracy. -/
theorem Codes.upper {hv : Measurable v} (codes : Codes p L m E x hv s u)
    (hc : ∃ T : Set A, T.Countable ∧ ∀ᵐ a ∂p, a ∈ T)
    (hL : Measurable L) (hm : Measurable m) (hf : E.Finite) (hx : x ∈ E)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hs : 0 ≤ s) (hb : u.b ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, walk_entropy p L (augment m (blank E x)) n ≤ n • ENNReal.ofReal (s+ε) := by
  have hp := factor_pos u hs
  have hd := div_pos hε hp
  filter_upwards [codes.realise hc hL hm hf hx hd] with n hn
  obtain ⟨k,j,d,B,hj,hfit,hq⟩ := hn
  exact hfit.upper_bound hL hm (measurable_blank hf x) he hi hs hb hj hd.le hq
    (div_mul_cancel₀ ε hp.ne').le

/-- Dimension and full tail recovery. Under a strict gap there are
two families of local tests and a coarse code. The finite alphabet
exhaustion, shell estimates and precision sequence are conclusions. -/
theorem of_codes {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Late p L m v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (chart : A → X)
    (tests : s < cap → ∀ᵐ a ∂p, ∃ n,
      Gap p (record p hL hv.1 (measurable_takeWord n)) chart a)
    (codes : s < cap → (∃ T : Set A, T.Countable ∧ ∀ᵐ a ∂p, a ∈ T) →
      ∀ E : Set A, E.Finite → E.Nonempty → (∀ a ∈ E, 0 < p {a}) →
        ∃ x ∈ E, ∃ u : Parameters, u.b ≤ 1 ∧ Codes p L m E x hv.1 s u) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine recover hL hm hv he hs hc hi chart tests ?_
  intro hdef hcnt E hf hn hp
  obtain ⟨x,hx,u,hb,codes⟩ := codes hdef hcnt E hf hn hp
  refine ⟨x,hx,u,hb,?_⟩
  intro δ hδ
  obtain ⟨n,⟨k,l,d,B,hw⟩,hn'⟩ := ((codes.realise hcnt hL hm hf hx hδ).and
    (eventually_gt_atTop 0)).exists
  exact ⟨n,k,l,d,B,hn',hw⟩

end Application

end LocalTest.Masked
end
