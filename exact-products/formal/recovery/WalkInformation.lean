import ConditionalEntropy
import ProductRates
import ResidualTests
import WordRates

/-! ### TailSplit -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y}
    {g : (ℕ → A) → Z}

open PairCost

variable {M G : Type*} [MeasurableSpace M] [MeasurableSpace G]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M]
    [Monoid G] [StandardBorelSpace G] [MeasurableMul₂ G]
    {L : A → G} {m : A → M}

omit [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSpace G]
    [StandardBorelSpace G] [MeasurableMul₂ G] in
lemma products_split (L : A → G) (w : ℕ → A) (n k : ℕ) :
    productAt L (k+n) w = productAt L n w * productAt L k (tailSeq n w) := by
  induction n generalizing w with
  | zero =>
    have h₁ : productAt L 0 w = 1 := by simp [productAt,position]
    rw [h₁,one_mul]
    rfl
  | succ n ih =>
    have hx (j : ℕ) : productAt L (j+1) w =
        L (w 0) * productAt L j (tailSeq 1 w) := position_step L (takeWord (j+1) w)
    rw [← Nat.add_assoc,hx,hx,ih, mul_assoc]
    rfl

def rebuild (L : A → G) (m : A → M) (n : ℕ)
    (u : ((Fin n → M) × G) × (ℕ → A)) : (ℕ → M) × (ℕ → G) :=
  ((glueMarks id n (u.1.1,(),marks m u.2)).2,
    fun k ↦ u.1.2 * productAt L k u.2)

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace G] [StandardBorelSpace M]
    [Nonempty M] in
lemma rebuild_measurable (hL : Measurable L) (hm : Measurable m) (n : ℕ) :
    Measurable (rebuild L m n) := by
  refine Measurable.prodMk ?_ (measurable_pi_lambda _ fun k ↦
    measurable_fst.snd.mul ((measurable_productAt hL k).comp measurable_snd))
  exact ((measurable_glue measurable_id n).comp (measurable_fst.fst.prodMk
    (measurable_const.prodMk ((measurable_marks hm).comp measurable_snd)))).snd

omit [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSpace G]
    [StandardBorelSpace G] [MeasurableMul₂ G] [MeasurableSpace M] [StandardBorelSpace M]
    [Nonempty M] in
lemma rebuild_eq (L : A → G) (m : A → M) (w : ℕ → A) (n : ℕ) :
    rebuild L m n ((m ∘ takeWord n w,productAt L n w),tailSeq n w) = view L m n w := by
  apply Prod.ext
  · exact congrArg Prod.snd (glue_actual m n ((),w))
  funext k
  exact (products_split L w n k).symm

end FlagRecovery.PositionTail
end

/-! ### TailStatistic -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]

/-- Test a function of the old word only after processing it through the
shared statistic. The same conditional kernel works after adding g. -/
theorem predict_from {W : Type*} [MeasurableSpace W] [StandardBorelSpace W]
    [Nonempty W] {w : Ω → W} {f : W → A}
    (hc : Measurable c) (hv : Measurable v) (hg : Measurable g)
    (hw : Measurable w) (hf : Measurable f)
    (K : Kernel (B × Y) W) [IsMarkovKernel K]
    (h : (μ.map fun x ↦ (((c x,v x),g x),w x)) =
      (μ.map fun x ↦ ((c x,v x),g x)) ⊗ₘ K.comap Prod.fst measurable_fst) :
    excess μ c (f ∘ w) g ≤ excess μ c (f ∘ w) v := by
  have ha := hf.comp hw
  have hu := hc.prodMk hv
  have he : (μ.map fun x ↦ (((c x,v x),g x), (f ∘ w) x)) =
      (μ.map fun x ↦ ((c x,v x),g x)) ⊗ₘ (K.map f).comap Prod.fst measurable_fst := by
    have he' := congrArg (Measure.map (Prod.map id f)) h
    rw [Measure.map_map (measurable_id.prodMap hf) ((hu.prodMk hg).prodMk hw),
      map_output _ _ hf] at he'
    refine he'.trans ?_
    apply Measure.compProd_congr
    filter_upwards with x
    rw [Kernel.map_apply _ hf,Kernel.comap_apply,Kernel.comap_apply,Kernel.map_apply _ hf]
  haveI := Kernel.IsMarkovKernel.map K hf
  have ht : excess μ (fun x ↦ (c x,v x)) (f ∘ w) g = 0 :=
    klDiv_eq_zero_iff.mpr (turn_around hu ha hg (K.map f) he)
  have hx := post_cost (μ := μ) hc ha (hv.prodMk hg) hg measurable_snd.snd
    (ae_of_all _ fun _ ↦ rfl)
  rwa [chain_cost hc ha hv hg,ht,add_zero] at hx

end FlagRecovery.PositionTail
end

/-! ### WalkLower -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y}
    {g : (ℕ → A) → Z}

open PairCost

variable {M G : Type*} [MeasurableSpace M] [MeasurableSpace G]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M]
    [Monoid G] [StandardBorelSpace G] [MeasurableMul₂ G]
    {L : A → G} {m : A → M}

variable [StandardBorelSpace Z] [Nonempty Z]

theorem dominates_later (hL : Measurable L) (hm : Measurable m)
    {n : ℕ} (hn : 0 < n) (hg : Measurable g)
    {H : (ℕ → M) × (ℕ → G) → Z} (hH : Measurable H)
    (h : ∀ᵐ w ∂iid p, H (view L m n w) = g w) :
    excess (iid p) (marks m) first g ≤ per_step p L m n := by
  obtain ⟨P,hP,hi⟩ := split_iid p n
  let c := fun x : Fin n → A ↦ (m ∘ x, position L x)
  have hc : Measurable c :=
    (measurable_pi_lambda _ fun i ↦ hm.comp (measurable_pi_apply i)).prodMk
      (measurable_position hL n)
  let d := fun x : (ℕ → M) × G ↦ (takeWord n x.1,x.2)
  have hd : Measurable d :=
    ((measurable_takeWord n).comp measurable_fst).prodMk measurable_snd
  let K := (posterior P c id).comap d hd
  refine predict_from (measurable_marks hm) (measurable_productAt hL n) hg
    (measurable_takeWord n) (measurable_pi_apply (⟨0,hn⟩ : Fin n)) K ?_
  let f := fun u : ((Fin n → M) × G) × (ℕ → A) ↦
    (((rebuild L m n u).1,u.1.2),H (rebuild L m n u))
  have hf : Measurable f := (((rebuild_measurable hL hm n).fst.prodMk measurable_fst.snd).prodMk
    (hH.comp (rebuild_measurable hL hm n)))
  refine keep_statistic (measurable_takeWord n) (measurable_tailSeq n) hi hc hf ?_
    (hd.comp measurable_fst) (ae_of_all _ fun _ ↦ rfl)
  filter_upwards [h] with w hw
  have hu : rebuild L m n (c (takeWord n w),tailSeq n w) = view L m n w :=
    rebuild_eq L m w n
  simp only [f,hu,hw]
  rfl

theorem rate_le_step (hL : Measurable L) (hm : Measurable m)
    {n : ℕ} (hn : 0 < n) :
    rate p L m ≤ per_step p L m n := by
  refine iSup_le fun g ↦ iSup_le fun hg ↦ ?_
  obtain ⟨_,hH,h⟩ := hg.2 n
  exact dominates_later hL hm hn hg.1 hH h

theorem walk_lower [IsLeftCancelMul G] (hL : Measurable L) (hm : Measurable m)
    (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    n • rate p L m ≤ walk_entropy p L m n := by
  induction n with
  | zero => rw [zero_smul]; exact bot_le
  | succ n ih =>
    rw [walk_recursion hL hm, succ_nsmul,add_comm]
    exact add_le_add (rate_le_step hL hm n.succ_pos) ih

end FlagRecovery.PositionTail
end

/-! ### WalkTest -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y}
    {g : (ℕ → A) → Z}

open PairCost

variable {M G : Type*} [MeasurableSpace M] [MeasurableSpace G]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M]
    [Monoid G] [StandardBorelSpace G] [MeasurableMul₂ G]
    {L : A → G} {m : A → M}

theorem le_by_walk [IsLeftCancelMul G] (hL : Measurable L) (hm : Measurable m)
    {n : ℕ} (hn : 0 < n) {b : ℝ≥0∞} (h : walk_entropy p L m n ≤ n • b) :
    rate p L m ≤ b := by
  have hr := (walk_lower hL hm p n).trans h
  rw [nsmul_eq_mul,nsmul_eq_mul] at hr
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hn.ne') (by finiteness)).mp hr

lemma close_cost {c : ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → c ≤ ENNReal.ofReal (b + ε)) : c ≤ ENNReal.ofReal b := by
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h 1 one_pos)
  rw [← ENNReal.ofReal_toReal hn,ENNReal.ofReal_le_ofReal_iff hb]
  exact le_of_forall_pos_le_add fun ε hε ↦
    ENNReal.toReal_le_of_le_ofReal (by positivity) (h ε hε)

theorem walk_upper [IsLeftCancelMul G] (hL : Measurable L) (hm : Measurable m)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, 0 < n ∧ walk_entropy p L m n ≤ n • ENNReal.ofReal (b+ε)) :
    rate p L m ≤ ENNReal.ofReal b := by
  refine close_cost hb fun ε hε ↦ ?_
  obtain ⟨n,hn,hc⟩ := h ε hε
  exact le_by_walk hL hm hn hc

end FlagRecovery.PositionTail
end
