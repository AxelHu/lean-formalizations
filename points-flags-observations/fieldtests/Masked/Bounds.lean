import Masked.Accounts
import ObservationWindow

/-! # The finite masked bound and recovery from a single length per accuracy -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked

section Evidence

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A M D : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace D]
    {m : A → M} {t : A → A} {n : ℕ} {d : (Fin n → A) → D}

abbrev Bundle (A M D : Type*) (n : ℕ) := (ℕ → M) × (Fin n → A) × D

def maskWord (t : A → A) (n : ℕ) (w : ℕ → A) := t ∘ takeWord n w

lemma measurable_maskWord (ht : Measurable t) (n : ℕ) :
    Measurable (maskWord t n) :=
  measurable_pi_lambda _ fun j => ht.comp ((measurable_pi_apply j).comp (measurable_takeWord n))

def evidence (m : A → M) (t : A → A) (d : (Fin n → A) → D) (w : ℕ → A) :
    Bundle A M D n := (marks m w,maskWord t n w,d (takeWord n w))

lemma measurable_evidence (hm : Measurable m) (ht : Measurable t) (hd : Measurable d) :
    Measurable (evidence m t d) :=
  (measurable_marks hm).prodMk ((measurable_maskWord ht n).prodMk (hd.comp (measurable_takeWord n)))

theorem prefix_evidence [Subsingleton M] [Nonempty M] (p : Measure A) [IsProbabilityMeasure p]
    (hm : Measurable m) (ht : Measurable t) (hd : Measurable d) :
    AtCut p (fun _ => n) (evidence m t d) := by
  let b : ℕ → M := Classical.arbitrary _
  have hu : Measurable (fun w : Fin n → A => t ∘ w) :=
    measurable_pi_lambda _ fun i => ht.comp (measurable_pi_apply i)
  exact fixed_report (measurable_evidence hm ht hd)
    ((measurable_const (a := b)).prodMk (hu.prodMk hd))
    (ae_of_all _ fun _ => Prod.ext (Subsingleton.elim _ _) rfl)

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M]
    [StandardBorelSpace D] [Nonempty D] {G : Type*} [MeasurableSpace G] [Monoid G]
    [StandardBorelSpace G] [MeasurableMul₂ G] {L : A → G}

theorem cover (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L)
    (hm : Measurable m) (ht : Measurable t) (hd : Measurable d) :
    walk_entropy p L (augment m t) n ≤
      entropy (iid p) (marks m) (d ∘ takeWord n) +
      entropy (iid p) (evidence m t d) (productAt L n) := by
  let f := fun z : ℕ → M × A => (Prod.fst ∘ z,Prod.snd ∘ takeWord n z)
  have hf : Measurable f := by
    exact (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst).prodMk
      (measurable_pi_lambda _ fun j => ((measurable_pi_apply j).comp (measurable_takeWord n)).snd)
  exact after_mask (measurable_marks hm) (measurable_maskWord ht n)
    (hd.comp (measurable_takeWord n)) (measurable_productAt hL n)
    (measurable_marks (measurable_augment hm ht)) hf (ae_of_all _ fun _ => rfl)

end Evidence

section Debit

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

/-- The coarse statistic is a function only of the initial word.
The charge accounts for its information with the original observation,
not with an independently resampled copy. -/
theorem budget (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (ht : Measurable t) (hd : Measurable d) (k : ℕ) :
    excess (iid p) (marks m) (d ∘ takeWord n) v +
      excess (iid p) (evidence m t d) (productAt L n) (fun w => (block n k w,v w)) ≤
      (n+k) • excess (iid p) (marks m) first v := by
  have hu : Measurable (fun w : Fin n → A => t ∘ w) :=
    measurable_pi_lambda _ fun i => ht.comp (measurable_pi_apply i)
  refine le_trans ?_ (total hL hm hv he n k)
  exact once (measurable_marks hm) (measurable_maskWord ht n) (hd.comp (measurable_takeWord n))
    (measurable_productAt hL n) ((measurable_block n k).prodMk hv)
    (measurable_takeWord n) hv (((hu.prodMk hd).prodMk (measurable_position hL n)).comp measurable_snd)
    (ae_of_all _ fun _ => rfl) measurable_snd.snd (ae_of_all _ fun _ => rfl)

theorem debit {s : ℝ} {e : ℝ≥0∞}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (ht : Measurable t) (hd : Measurable d) (k : ℕ)
    (lower : n • ENNReal.ofReal s ≤ excess (iid p) (marks m) (d ∘ takeWord n) v + e) :
    excess (iid p) (evidence m t d) (productAt L n) (fun w => (block n k w,v w)) ≤
      k • ENNReal.ofReal s + e := by
  have h := budget hL hm hv he ht hd k
  rw [hi,add_smul] at h
  have hn : n • ENNReal.ofReal s ≠ ∞ := by
    rw [← ENNReal.ofReal_nsmul]; exact ENNReal.ofReal_ne_top
  apply ENNReal.le_of_add_le_add_left hn
  apply (add_le_add_left lower _).trans
  rw [add_right_comm,← add_assoc]
  exact add_le_add_left h _

end Debit

section Finite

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

/-- The actual experiment starts with a fresh stream, keeps k
of its letters and moves its reading by the proposed product. -/
abbrev experiment (p : Measure A) [IsProbabilityMeasure p] (G : Type*) [Group G]
    [MeasurableSpace G] [MulAction G Y] [MeasurableSMul₂ G Y]
    (H : Type*) [MeasurableSpace H] (hv : Measurable v) (k : ℕ) :
    Kernel (H × G) ((Fin k → A) × Y) :=
  (law (iid p) (measurable_channel (G := G) hv (measurable_takeWord k))).comap
    Prod.snd measurable_snd

def trials (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (t : A → A) (d : (Fin n → A) → D) (hv : Measurable v)
    (u : Parameters) (k l : ℕ) (B : Bundle A M D n → ℝ≥0∞) : Prop :=
  ∀ᵐ b ∂(iid p).map (evidence m t d),
    admissible (posterior (iid p) (evidence m t d) (productAt L n))
      (experiment p G _ hv k) u l b (B b)

/-- Finite masked estimate in nats. All inputs are either properties
of the coarse code or local tests and shell counts for one actual
future. No split, packing tree, or conditional information bound. -/
theorem finite {s : ℝ} {e f : ℝ≥0∞} {l : ℕ} {u : Parameters} {B : Bundle A M D n → ℝ≥0∞}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (ht : Measurable t) (hd : Measurable d)
    (upper : entropy (iid p) (marks m) (d ∘ takeWord n) ≤ n • ENNReal.ofReal s + f)
    (lower : n • ENNReal.ofReal s ≤ excess (iid p) (marks m) (d ∘ takeWord n) v + e)
    (hb : u.b ≤ 1) (hl : u.threshold ≤ l) (tests : trials p L m t d hv u k l B) :
    walk_entropy p L (augment m t) n ≤ n • ENNReal.ofReal s + f +
      ENNReal.ofReal u.constant * (k • ENNReal.ofReal s + e +
        ENNReal.ofReal (exp (-(l:ℝ))) * ∫⁻ b, B b ∂(iid p).map (evidence m t d)) := by
  apply (cover p hL hm ht hd).trans
  apply add_le_add upper
  have hj := (prefix_evidence p hm ht hd).report hL hv he (measurable_takeWord k)
  apply (conditional_bound u (measurable_evidence hm ht hd) (measurable_productAt hL n)
    ((measurable_block n k).prodMk hv) (experiment p G _ hv k) hj hb hl tests).trans
  exact mul_le_mul_right (add_le_add_left (debit hL hm hv he hi ht hd k lower) _) _

end Finite

section Margin

variable (u : Parameters) {n k : ℕ} {s δ ε : ℝ}

/-- If the two coarse errors, the relative extra length and the
mean shell penalty are all at most δ per step, the following
single factor converts δ to the total rate loss. -/
def factor (s : ℝ) := 1 + u.constant * (s + 2)

theorem factor_pos (hs : 0 ≤ s) : 0 < factor u s := by
  have hc := u.constant_le
  unfold factor
  positivity

theorem margin (hs : 0 ≤ s) (hd : 0 ≤ δ) (hk : (k:ℝ) ≤ n * δ) {b : ℝ≥0∞}
    (hb : b ≤ n • ENNReal.ofReal δ) (he : δ * factor u s ≤ ε) :
    n • ENNReal.ofReal s + n • ENNReal.ofReal δ + ENNReal.ofReal u.constant *
      (k • ENNReal.ofReal s + n • ENNReal.ofReal δ + b) ≤ n • ENNReal.ofReal (s+ε) := by
  apply le_trans (add_le_add_right (mul_le_mul_right (add_le_add_right hb _) _) _)
  have hc : 0 ≤ u.constant := zero_le_one.trans u.constant_le
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hkn : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  simp only [← ENNReal.ofReal_nsmul]
  simp only [nsmul_eq_mul]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hs) hc
  have h2 := mul_le_mul_of_nonneg_left he hn
  unfold factor at h2
  linarith only [h1,h2]

end Margin

section Fit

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

/-- Data for one finite experiment at one requested accuracy. -/
structure Fit (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (t : A → A) (d : (Fin n → A) → D) (hv : Measurable v)
    (u : Parameters) (s δ : ℝ) (k l : ℕ) (B : Bundle A M D n → ℝ≥0∞) : Prop where
  measurable : Measurable d
  upper : entropy (iid p) (marks m) (d ∘ takeWord n) ≤ n • ENNReal.ofReal s + n • ENNReal.ofReal δ
  lower : n • ENNReal.ofReal s ≤ excess (iid p) (marks m) (d ∘ takeWord n) v + n • ENNReal.ofReal δ
  length : (k:ℝ) ≤ n * δ
  local_tests : trials p L m t d hv u k l B

variable {s δ ε : ℝ} {l : ℕ} {u : Parameters} {B : Bundle A M D n → ℝ≥0∞}

theorem Fit.upper_bound {hv : Measurable v} (h : Fit p L m t d hv u s δ k l B)
    (hL : Measurable L) (hm : Measurable m) (ht : Measurable t)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hs : 0 ≤ s) (hb : u.b ≤ 1) (hl : u.threshold ≤ l) (hd : 0 ≤ δ)
    (shell : ENNReal.ofReal (exp (-(l:ℝ))) * (∫⁻ b, B b ∂(iid p).map (evidence m t d))
       ≤ n • ENNReal.ofReal δ) (hε : δ * factor u s ≤ ε) :
    walk_entropy p L (augment m t) n ≤ n • ENNReal.ofReal (s+ε) :=
  (finite hL hm hv he hi ht h.measurable h.upper h.lower hb hl h.local_tests).trans
    (margin u hs hd h.length shell hε)

/-- For boundary recovery it suffices to find one length per accuracy.
The search may use different charts, precisions and codes each time. -/
def Available (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (t : A → A) (hv : Measurable v) (s : ℝ) : Prop :=
  ∃ u : Parameters, u.b ≤ 1 ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (n k l : ℕ) (d : (Fin n → A) → ℕ) (B : Bundle A M ℕ n → ℝ≥0∞),
      0 < n ∧ u.threshold ≤ l ∧ Fit p L m t d hv u s δ k l B ∧
      ENNReal.ofReal (exp (-(l:ℝ))) * (∫⁻ b, B b ∂(iid p).map (evidence m t d))
        ≤ n • ENNReal.ofReal δ

theorem Available.bound {hv : Measurable v} (h : Available p L m t hv s)
    (hL : Measurable L) (hm : Measurable m) (ht : Measurable t)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ walk_entropy p L (augment m t) n ≤ n • ENNReal.ofReal (s+ε) := by
  obtain ⟨u,hb,hu⟩ := h
  have hp := factor_pos u hs
  have hd := div_pos hε hp
  obtain ⟨n,k,l,d,B,hn,hl,hf,hq⟩ := hu _ hd
  exact ⟨n,hn,hf.upper_bound hL hm ht he hi hs hb hl hd.le hq (div_mul_cancel₀ ε hp.ne').le⟩

end Fit

section Recover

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

/-- The strict test reduction using actual measurable future experiments
for both countability and masking. No entropy bound, finite support
assumption on the letter law, or tree estimate is supplied. -/
theorem recover {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Late p L m v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (chart : A → X)
    (tests : s < cap → ∀ᵐ a ∂p, ∃ n,
      Gap p (record p hL hv.1 (measurable_takeWord n)) chart a)
    (codes : s < cap → (∃ T : Set A, T.Countable ∧ ∀ᵐ a ∂p, a ∈ T) →
      ∀ E : Set A, E.Finite → E.Nonempty → (∀ a ∈ E, 0 < p {a}) →
        ∃ x ∈ E, Available p L m (blank E x) hv.1 s) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine dimension_and_recovery hL hm hv he hs hc hi ?_
  intro hdef
  have step := step_of_finite hL hm hv.1 he (hi.trans_ne ENNReal.ofReal_ne_top)
  have hcnt := windows hL hv.1 he step chart (tests hdef)
  refine ⟨hcnt,?_⟩
  intro E hf hn hp ε hε
  obtain ⟨x,hx,hfit⟩ := codes hdef hcnt E hf hn hp
  have ht : Measurable (blank E x) := by
    classical
    exact Measurable.ite hf.measurableSet measurable_const measurable_id
  exact ⟨x,hx,hfit.bound hL hm ht he hi hs hε⟩

end Recover

end LocalTest.Masked
end
