import Masked.Main

/-! # Finite prefix and infinite mask give the same conditional entropy -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

section Prefix

variable {A Z : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {p : Measure A} [IsProbabilityMeasure p] {n : ℕ}

/-- Suppose a full record is assembled from the prefix report
and the unused suffix, and reveals the report. For every prefix
statistic the two conditional entropies agree, including infinity. -/
theorem prefix_only {C T : Type*} [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    {c : (ℕ → A) → C} {a : (ℕ → A) → Z} {t : (ℕ → A) → T}
    (hc : Measurable c) (ha : Measurable a) (ht : Measurable t)
    {w : (Fin n → A) → C × Z} (hw : Measurable w)
    (hp : ∀ᵐ z ∂iid p, w (takeWord n z) = (c z,a z))
    {f : T → C} (hf : Measurable f) (he : ∀ᵐ z ∂iid p, f (t z) = c z)
    {g : C × (ℕ → A) → T} (hg : Measurable g)
    (hs : ∀ᵐ z ∂iid p, g (c z,tailSeq n z) = t z) :
    entropy (iid p) t a = entropy (iid p) c a := by
  apply le_antisymm (decrease hc ha ht hf he)
  let b := fun _ : ℕ → A => ()
  have hb : Measurable b := measurable_const
  have hr := hb.prodMk hc
  have hu := measurable_tailSeq (A := A) n
  have hcut : AtCut p (fun _ => n) (fun z => (b z,c z,a z)) := by
    apply fixed_report (hb.prodMk (hc.prodMk ha)) (f := fun v => ((),w v)) (measurable_const.prodMk hw)
    filter_upwards [hp] with z hz using Prod.ext rfl hz
  have hz : excess (iid p) b (fun z => (c z,a z)) (tailSeq n) = 0 :=
    free hb hcut measurable_id
  rw [swap_cost hb (hc.prodMk ha) hu,chain_cost hb hu hc ha] at hz
  have hz' := ((add_eq_zero_iff_of_nonneg (zero_le _) (zero_le _)).mp hz).2
  apply (decrease hr ha hc (measurable_const.prodMk measurable_id)
    (ae_of_all _ fun _ => rfl)).trans
  rw [entropy_refine hr hu ha,hz',zero_add]
  exact decrease ht ha (hr.prodMk hu) (hg.comp (measurable_fst.snd.prodMk measurable_snd)) hs

end Prefix

section Equality

variable {A M G : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace G] [Monoid G] [StandardBorelSpace G] [MeasurableMul₂ G]
    {L : A → G} {m : A → M} {t : A → A}

theorem mask_exact (p : Measure A) [IsProbabilityMeasure p] (hL : Measurable L)
    (hm : Measurable m) (ht : Measurable t) (n : ℕ) :
    walk_entropy p L (augment m t) n = entropy (iid p) (maskWord t n) (productAt L n) := by
  let f := fun z : ℕ → M × A => Prod.snd ∘ takeWord n z
  have hf : Measurable f :=
    measurable_pi_lambda _ fun j => ((measurable_pi_apply j).comp (measurable_takeWord n)).snd
  have hc : Measurable (fun w : Fin n → A => t ∘ w) :=
    measurable_pi_lambda _ fun i => ht.comp (measurable_pi_apply i)
  let r := fun z : (Fin n → A) × (ℕ → A) => (glueMarks id n (z.1,(),marks t z.2)).2
  have hr : Measurable r :=
    ((measurable_glue measurable_id n).comp (measurable_fst.prodMk
      (measurable_const.prodMk ((measurable_marks ht).comp measurable_snd)))).snd
  let x : M := Classical.arbitrary M
  let g := fun z i => (x,r z i)
  have hg : Measurable g :=
    measurable_pi_lambda _ fun i => measurable_const.prodMk ((measurable_pi_apply i).comp hr)
  refine prefix_only (measurable_maskWord ht n) (measurable_productAt hL n)
    (measurable_marks (measurable_augment hm ht)) (hc.prodMk (measurable_position hL n))
    (ae_of_all _ fun _ => rfl) hf (ae_of_all _ fun _ => rfl) hg ?_
  apply ae_of_all
  intro w
  have he : r (maskWord t n w,tailSeq n w) = marks t w :=
    congrArg Prod.snd (glue_actual t n ((),w))
  funext i
  exact Prod.ext (Subsingleton.elim _ _) (congrFun he i)

end Equality

section Conclusion

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {hv : Measurable v}
    {E : Set A} {x : A} {s : ℝ} {u : Parameters}

/-- Exact formulation with the finite mask prefix as in the
local testing paper. This uses no extra entropy hypothesis. -/
theorem MatrixData.prefix_upper (h : MatrixData I p L m E x hv s u)
    (hc : ∃ T : Set A, T.Countable ∧ ∀ᵐ a ∂p, a ∈ T)
    (hL : Measurable L) (hm : Measurable m) (hf : E.Finite) (hx : x ∈ E)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, entropy (iid p) (maskWord (blank E x) n) (productAt L n) ≤ n • ENNReal.ofReal (s+ε) := by
  filter_upwards [h.upper hc hL hm hf hx he hi hs hε] with n hn
  rwa [← mask_exact p hL hm (measurable_blank hf x) n]

end Conclusion

end LocalTest.Masked
end
