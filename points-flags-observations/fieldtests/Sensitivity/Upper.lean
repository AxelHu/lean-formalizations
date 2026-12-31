import Sensitivity.Debit

/-! # Two finite enlargements and the masked rate bound -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Sensitivity

section Survey

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {t : A → A} {n k : ℕ} {d b : (Fin n → A) → ℕ}
    {s ε : ℝ}
variable [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {I : Type*} [Fintype I] [LinearOrder I] [Nonempty I] {hv : Measurable v}
    {E : Set A} {x : A} {u : Parameters}
    {g : G → Basis I} {T : Set A}
    {F : (ℕ → A) → Basis I} {R : Y → Basis I}
omit [Nonempty I] in
/-- The same survey works for the entropy budget, the forecast
and the actual local tests. Its unconditioned entropy may be infinite. -/
theorem surveys (h : Rings g p L T hv u)
    (hg : Lifts g) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T) (hL : Measurable L)
    (hm : Measurable m) (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hd : Transfer g ((iid p).map v)) (hf : Adapted p (Walk g L) F)
    (hr : ∀ᵐ w ∂iid p, F w = R (v w)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Set A, E.Finite → p.real Eᶜ ≤ δ → ∀ x ∈ E,
      ∀ l : ℕ → ℕ, Scale.Slow l → ∀ᶠ n in atTop,
        ∃ (k : ℕ) (d : (Fin n → A) → ℕ), Measurable d ∧
          Balance p m (blank E x) d v s ε ∧ (k:ℝ) ≤ n*ε ∧
          Reading I p L m E x d hv u k (l n) := by
  have hu := (Probe.trivial_base (μ := iid p) (measurable_marks hm)
    measurable_first hv).symm.trans hi
  obtain ⟨δ,hδ,hlow⟩ := mask_accuracy (D := ℕ) hv (half_pos hε) hu.ge
  refine ⟨δ,hδ,?_⟩
  intro E hE hmass x hx l hl
  obtain ⟨H,hH⟩ := prices hE
  obtain ⟨β,σ,hβ,hσ,hc'⟩ := settings (half_pos hε) hH.cost
  obtain ⟨e,hE'⟩ := Countable.exists_injective_nat (I → ℤ)
  obtain ⟨a,k,C,hc,ha,ha',hk,hring⟩ := h.scales
  have hZ := measurable_profile hT (Walk g L)
  have hsym := (stable hg hf hT ht).unit hE hx
    (half_pos (half_pos hε)) hE' hZ
  filter_upwards [hl.1.eventually hring,hd.predict hg hv hL he hT ht hδ,
    survey_lists hf hT ht hr hE' hl hc ha ha' hβ hσ,small_horizon hl hc hk hε,
    hc',hsym] with n hn hp htt hsize hfee hsym'
  have h₁ := words_countable hT n
  have h₂ := words_ae ht n
  obtain ⟨r⟩ := survey (ha (l n)) (g ∘ position L) h₁
  have hrd := r.measurable h₁
  have hrd' := hrd.comp (measurable_takeWord n)
  have hb := measurable_code (hZ n) 1 e
  obtain ⟨S,hS,hs,hlist⟩ := htt r
  refine ⟨k (l n),r.report,hrd,?_,hsize,r.reading (ha _) hg hm hE h₁ h₂ (hn n)⟩
  exact balance hL hm hv he hi (measurable_blank hE x) hrd hb hε
    (hlow E hE hmass x _ hrd' n (hp _ (ha _) r)) hsym'
    (patch_cost hm hv hrd hb hH hx (half_pos hε) hβ hS hs hlist hfee)

end Survey

section Enlarge

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {t : A → A} {n k : ℕ} {d b : (Fin n → A) → ℕ}
    {s ε : ℝ}
omit [Subsingleton M] [MeasurableInv G] in
theorem enlarge {E F : Set A} {x : A}
    (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L) (hm : Measurable m)
    (hE : E.Finite) (hF : F.Finite) (hs : E ⊆ F) (hx : x ∈ E) (n : ℕ) :
    walk_entropy p L (augment m (blank E x)) n ≤
      walk_entropy p L (augment m (blank F x)) n := by
  have h := measurable_blank hF x
  let f := fun z : ℕ → M × A => fun i => ((z i).1,blank F x (z i).2)
  have hf : Measurable f := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i).fst.prodMk (h.comp (measurable_pi_apply i).snd)
  refine decrease (measurable_marks (measurable_augment hm h)) (measurable_productAt hL n)
    (measurable_marks (measurable_augment hm (measurable_blank hE x))) hf ?_
  apply ae_of_all
  intro w
  funext i
  refine Prod.ext ?_ ?_
  · rfl
  change blank F x (blank E x (w i)) = blank F x (w i)
  by_cases hw : w i ∈ E
  · simp [blank,hw,hs hw,hs hx]
  rw [show blank E x (w i) = w i by simp [blank,hw]]

end Enlarge

section Upper

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {t : A → A} {n k : ℕ} {d b : (Fin n → A) → ℕ}
    {s ε : ℝ}
variable [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {I : Type*} [Fintype I] [LinearOrder I] [Nonempty I] {hv : Measurable v}
    {E : Set A} {x : A} {u : Parameters}
    {g : G → Basis I} {T : Set A}
    {F : (ℕ → A) → Basis I} {R : Y → Basis I}
open Scale

/-- Two finite enlargements serve different purposes. The first is fixed before
choosing the precision. The second is used only for the shell cost. -/
theorem masked_word (h : Rings g p L T hv u)
    (hg : Lifts g) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T) (hL : Measurable L)
    (hm : Measurable m) (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hd : Transfer g ((iid p).map v)) (hf : Adapted p (Walk g L) F)
    (hr : ∀ᵐ w ∂iid p, F w = R (v w))
    (hs : 0 ≤ s) (hE : E.Finite) (hx : x ∈ E) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, walk_entropy p L (augment m (blank E x)) n ≤
      n • ENNReal.ofReal (s+ε) := by
  let δ := ε / factor u s
  have hp := factor_pos u hs
  have hδ : 0 < δ := div_pos hε hp
  obtain ⟨σ,hσ,hbudget⟩ := surveys h hg hT ht hL hm he hi hd hf hr hδ
  have hc : ∃ T : Set A, T.Countable ∧ ∀ᵐ a ∂p, a ∈ T := ⟨T,hT,ht⟩
  obtain ⟨J,hJ,_,_,hmass⟩ := finite_atoms hc σ hσ
  let U := E ∪ J
  have hU := hE.union hJ
  have hsub : E ⊆ U := subset_union_left
  have hu : p.real Uᶜ ≤ σ :=
    (measureReal_mono (compl_subset_compl.mpr (show J ⊆ U from subset_union_right))).trans hmass
  obtain ⟨l,hl,hb⟩ := choose_length p hc hU (degree I) (Fintype.card (I × I))
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/δ))
  filter_upwards [hbudget U hU hu x (hsub hx) l hl,
    hl.1.eventually (eventually_ge_atTop u.threshold),hn] with n hq hn' hn''
  obtain ⟨S,hS,hU',he'⟩ := hb n
  obtain ⟨k,d,hd',balance',hk,hr'⟩ := hq
  have hc' := hr'.chart h.dimension (hsub hx) hS hU'
  have ht' := hc'.trials hL hm hd' hU (hsub hx)
  apply (enlarge p hL hm hE hU hsub hx n).trans
  apply (conditional_finite hL hm hv he hi (measurable_blank hU x) hd'
    balance'.upper balance'.lower h.hit hn' ht').trans
  apply margin u hs hδ.le hk _ (div_mul_cancel₀ ε hp.ne').le
  apply (discounted p hS.measurableSet hU' (hsub hx) m d he').trans
  rw [← ENNReal.ofReal_nsmul,nsmul_eq_mul,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hδ).mp hn'')

end Upper

end LocalTest.Masked.Sensitivity
end
