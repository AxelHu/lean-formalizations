import Masked.Cells
import ObservationReport

/-! # Chain rule and the cost of keeping a block of future symbols -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked

section Decrease

variable {Ω C X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y] {r : Measure Ω} [IsProbabilityMeasure r]
    {c : Ω → C} {a : Ω → X} {v : Ω → Y}


variable [StandardBorelSpace C] [Nonempty C]

theorem contains (hc : Measurable c) (ha : Measurable a) (hv : Measurable v) :
    excess r c a (fun z => (v z,a z)) = entropy r c a := by
  apply le_antisymm
  · rw [entropy_refine hc (hv.prodMk ha) ha,swap_cost hc ha (hv.prodMk ha)]
    exact le_self_add
  exact post_cost hc ha (hv.prodMk ha) ha measurable_snd.snd (ae_of_all _ fun _ => rfl)

/-- The reference of the poorer predictor may still be used at a
finer record. Its regret is the entire gain in conditional entropy,
even when no subtraction of the two costs would make sense. -/
theorem decrease_identity (hc : Measurable c) (ha : Measurable a) (hv : Measurable v)
    {f : Y → C} (hf : Measurable f) (he : ∀ᵐ z ∂r, f (v z) = c z) :
    entropy r c a = given r v a ((posterior r c a).comap f hf) + entropy r v a := by
  let K := posterior r c a
  have h := refine_factor (hv.prodMk ha) ha (hf.comp measurable_fst)
    (v := c) he K
  have h' := refine_factor (μ := r) (hv.prodMk ha) ha measurable_fst
    (v := v) (ae_of_all _ fun _ => rfl) (K.comap f hf)
  have hz : given r c a K = 0 := by
    unfold given K
    rw [joint_posterior ha, klDiv_self]
  rw [excess_gap (hv.prodMk ha),hz,zero_add,contains hc ha hv] at h
  rw [excess_gap (hv.prodMk ha),contains hv ha hv] at h'
  exact h.symm.trans h'

theorem decrease (hc : Measurable c) (ha : Measurable a) (hv : Measurable v)
    {f : Y → C} (hf : Measurable f) (he : ∀ᵐ z ∂r, f (v z) = c z) :
    entropy r v a ≤ entropy r c a := by
  rw [decrease_identity hc ha hv hf he]
  exact le_add_self

end Decrease

section Accounts

variable {Ω C X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y] {r : Measure Ω} [IsProbabilityMeasure r]
    {c : Ω → C} {a : Ω → X} {v : Ω → Y}

variable [StandardBorelSpace C] [Nonempty C]
    {M D : Type*} [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {m : Ω → M} {d : Ω → D}

/-- The full mask t reveals the base m and the prefix mask c.
A separate coarse description d need only be paid for over m. -/
theorem after_mask {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    {t : Ω → T} (hm : Measurable m) (hc : Measurable c) (hd : Measurable d)
    (ha : Measurable a) (ht : Measurable t) {f : T → M × C} (hf : Measurable f)
    (he : ∀ᵐ z ∂r, f (t z) = (m z,c z)) :
    entropy r t a ≤ entropy r m d + entropy r (fun z => (m z,c z,d z)) a := by
  apply (decrease (hm.prodMk hc) ha ht hf he).trans
  rw [entropy_refine (hm.prodMk hc) hd ha]
  apply add_le_add
  · apply le_trans _ (decrease hm hd (hm.prodMk hc) measurable_fst (ae_of_all _ fun _ => rfl))
    rw [entropy_refine (hm.prodMk hc) ha hd,swap_cost (hm.prodMk hc) hd ha]
    exact le_self_add
  exact decrease (hm.prodMk (hc.prodMk hd)) ha ((hm.prodMk hc).prodMk hd)
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    (ae_of_all _ fun _ => rfl)

/-- Charge the coarse observation against exactly the same information
budget as the local tests. This statement permits infinite costs. -/
theorem once {W Z : Type*} [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {w : Ω → W} {y : Ω → Z}
    (hm : Measurable m) (hc : Measurable c) (hd : Measurable d)
    (ha : Measurable a) (hv : Measurable v) (hw : Measurable w) (hy : Measurable y)
    {f : M × W → (C × D) × X} (hf : Measurable f)
    (he : ∀ᵐ z ∂r, f (m z,w z) = ((c z,d z),a z))
    {g : M × Y → Z} (hg : Measurable g) (hr : ∀ᵐ z ∂r, g (m z,v z) = y z) :
    excess r m d y + excess r (fun z => (m z,c z,d z)) a v ≤ excess r m w v := by
  rw [swap_cost hm hw hv]
  apply le_trans _ (post_cost hm hv hw ((hc.prodMk hd).prodMk ha) hf he)
  rw [chain_cost hm hv (hc.prodMk hd) ha,swap_cost (hm.prodMk (hc.prodMk hd)) ha hv]
  apply add_le_add_left _ _
  apply (post_cost hm hd hv hy hg hr).trans
  rw [swap_cost hm hd hv]
  exact post_cost hm hv (hc.prodMk hd) hd measurable_snd.snd (ae_of_all _ fun _ => rfl)

end Accounts

section Fresh

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A H Z : Type*} [MeasurableSpace A] [MeasurableSpace H] [MeasurableSpace Z]
    {p : Measure A} [IsProbabilityMeasure p] {n : ℕ} {C : (ℕ → A) → H}

/-- A prefix statistic, with changes on a null set allowed. -/
theorem fixed_report (hc : Measurable C) {f : (Fin n → A) → H}
    (hf : Measurable f) (he : ∀ᵐ w ∂iid p, f (takeWord n w) = C w) :
    AtCut p (fun _ => n) C := by
  refine ⟨measurable_const,hc,?_⟩
  intro k
  by_cases e : n = k
  · subst k
    refine ⟨univ,f,MeasurableSet.univ,hf,?_⟩
    filter_upwards [he] with w hw
    simp [hw]
  obtain ⟨w,_⟩ := he.exists
  exact ⟨∅,fun _ => C w,MeasurableSet.empty,measurable_const,
    ae_of_all _ fun _ => by simp [e]⟩

theorem product_after (h : AtCut p (fun _ => n) C) {D : (ℕ → A) → Z}
    (hd : Measurable D) :
    (iid p).map (fun w => (C w,D (tailSeq n w))) =
      ((iid p).map C).prod ((iid p).map (D ∘ tailSeq n)) := by
  have hx := congrArg (Measure.map (Prod.map (id : H → H) D)) h.independent
  rw [Measure.map_map (measurable_id.prodMap hd) (h.record_meas.prodMk (measurable_tailSeq n)),
    ← Measure.map_prod_map _ _ measurable_id hd,Measure.map_id] at hx
  have ht := congrArg Measure.snd h.independent
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) h.record_meas.aemeasurable
  rw [Measure.snd_map_prodMk h.record_meas,Measure.snd_prod] at ht
  rw [← Measure.map_map hd (measurable_tailSeq n),ht]
  exact hx

variable {M : Type*} [MeasurableSpace M] [Subsingleton M]
    [StandardBorelSpace Z] [Nonempty Z]

theorem free {m : (ℕ → A) → M} (hm : Measurable m)
    (h : AtCut p (fun _ => n) (fun w => (m w,C w))) {D : (ℕ → A) → Z}
    (hd : Measurable D) :
    excess (iid p) m C (D ∘ tailSeq n) = 0 := by
  have e : (posterior (iid p) m (D ∘ tailSeq n)).comap
      (Prod.fst : M × H → M) measurable_fst =
      Kernel.const _ ((iid p).map (D ∘ tailSeq n)) := by
    ext z s
    rw [Kernel.comap_apply, Kernel.const_apply, singleton_posterior (hd.comp (measurable_tailSeq n)) hm]
  rw [excess,e,Measure.compProd_const,klDiv_eq_zero_iff]
  exact product_after h hd

end Fresh

section Suffix

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}

def block (n k : ℕ) (w : ℕ → A) := takeWord k (tailSeq n w)

omit [StandardBorelSpace A] [Nonempty A] in
lemma measurable_block (n k : ℕ) : Measurable (block (A := A) n k) :=
  (measurable_takeWord k).comp (measurable_tailSeq n)

/-- Future letters themselves are free. Their joint use with the
reading is charged to the enlarged prefix, without a letter entropy. -/
theorem suffix (hm : Measurable m) (hv : Measurable v) (n k : ℕ) :
    excess (iid p) (marks m) (takeWord n) (fun w => (block n k w,v w)) ≤
      excess (iid p) (marks m) (takeWord (n+k)) v := by
  let b : ℕ → M := Classical.arbitrary _
  have h := measurable_marks hm
  have hw := measurable_takeWord (A := A) n
  have hb := measurable_block (A := A) n k
  have hc : AtCut p (fun _ => n) (fun w => (marks m w,takeWord n w)) := by
    apply fixed_report (h.prodMk hw) (f := fun a => (b,a))
      (measurable_const.prodMk measurable_id)
    exact ae_of_all _ fun _ => Prod.ext (Subsingleton.elim _ _) rfl
  have hz : excess (iid p) (marks m) (takeWord n) (block n k) = 0 :=
    free h hc (measurable_takeWord k)
  rw [chain_cost h hw hb hv,hz,zero_add,swap_cost h (measurable_takeWord (n+k)) hv,
    swap_cost (h.prodMk hb) hw hv]
  let f := fun z : (ℕ → M) × (Fin (n+k) → A) =>
    ((fun i : Fin k => z.2 ⟨i.val+n,by omega⟩),fun i : Fin n => z.2 ⟨i.val,by omega⟩)
  have hf : Measurable f := by unfold f; fun_prop
  have e : ∀ᵐ w ∂iid p, f (marks m w,takeWord (n+k) w) = (block n k w,takeWord n w) := by
    apply ae_of_all
    intro w
    refine Prod.ext ?_ rfl
    funext i
    simp only [f,block,takeWord,tailSeq,Nat.add_comm]
  apply le_trans _ (post_cost h hv (measurable_takeWord (n+k)) (hb.prodMk hw) hf e)
  rw [chain_cost h hv hb hw]
  exact le_add_self

end Suffix

section Total

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}

omit [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] in
theorem shifted_tape : tape (tailSeq 1) first = (id : (ℕ → A) → (ℕ → A)) := by
  funext w n
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    change first ((tailSeq 1)^[n+1] w) = _
    rw [Function.iterate_succ_apply]
    exact ih (tailSeq 1 w)

omit [Subsingleton M] in
theorem word_total (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) (n : ℕ) :
    excess (iid p) (marks m) (takeWord n) v = n • excess (iid p) (marks m) first v := by
  have h := prefix_excess (mark_record p hm) (action_record hL hm hv he) hv n
  rw [shifted_tape] at h
  exact h

theorem total (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) (n k : ℕ) :
    excess (iid p) (marks m) (takeWord n) (fun w => (block n k w,v w)) ≤
      (n+k) • excess (iid p) (marks m) first v :=
  (suffix hm hv n k).trans_eq (word_total hL hm hv he (n+k))

end Total

end LocalTest.Masked
end
