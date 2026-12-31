import Typical.Tail

/-! # Repairing rare labels by filling only the hidden positions -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Typical

section Patch

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {A : Type*} {n : ℕ} {E : Set A} {x : A}
    {d : (Fin n → A) → ℕ} {F : Finset ℕ}
/-- On discarded labels, the substitute only fills the masked letters.
The label zero remains reserved for points outside the allowed support. -/
structure Patch (E : Set A) (x : A) (d : (Fin n → A) → ℕ) (F : Finset ℕ) (M : ℝ) where
  code : (Fin n → A) → ℕ
  extra : Finset ℕ
  size : (extra.card : ℝ) ≤ exp (n*M)
  valid : ∀ w, code w ≠ 0 ↔ d w ≠ 0
  same : ∀ w, d w ∈ F → code w = d w
  other : ∀ w, d w ≠ 0 → d w ∉ F → code w ∈ extra
  refine : ∀ w z, code w = code z → blank E x ∘ w = blank E x ∘ z → d w = d z

theorem patches (hf : E.Finite) (hx : x ∈ E) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (d : (Fin n → A) → ℕ) (F : Finset ℕ),
      Nonempty (Patch E x d F M) := by
  classical
  letI : Fintype E := hf.fintype
  let M : ℝ := Fintype.card E + 1
  refine ⟨M,by unfold M; positivity,?_⟩
  intro n d F
  choose f he using fun w : Fin n → A => filled hx w
  obtain ⟨e,hi⟩ := Countable.exists_injective_nat (Fin n → E)
  let r (w : Fin n → A) := d w = 0 ∨ d w ∈ F
  let k := F.sup id
  let num (z : Fin n → E) := k + 1 + e z
  let code (w) := if r w then d w else num (f w)
  have lo (w) (hw : r w) : d w ≤ k := by
    rcases hw with hw|hw
    · rw [hw]; exact Nat.zero_le _
    exact Finset.le_sup (f := id) hw
  have high (z) : k < num z := by unfold num; omega
  refine ⟨⟨code,Finset.univ.image num,?_,?_,fun w hw => if_pos (Or.inr hw),?_,?_⟩⟩
  · apply (Nat.cast_le (α := ℝ) |>.mpr Finset.card_image_le).trans
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,exp_nat_mul]
    have hk : (Fintype.card E:ℝ) ≤ exp M := by unfold M; linarith [add_one_le_exp M]
    exact pow_le_pow_left₀ (by positivity) hk _
  · intro w
    by_cases hw : r w
    · simp only [code,if_pos hw]
    simp only [code,if_neg hw]
    exact iff_of_true (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (high _)))
      (fun h => hw (Or.inl h))
  · intro w hw hw'
    have h : ¬ r w := fun p => p.elim hw hw'
    rw [show code w = _ from if_neg h]
    exact Finset.mem_image.mpr ⟨f w,Finset.mem_univ _,rfl⟩
  · intro w z hc hm
    unfold code at hc
    split_ifs at hc with hw hz hz
    · exact hc
    · exact ((high _).not_ge (hc ▸ lo _ hw)).elim
    · exact ((high _).not_ge (hc.symm ▸ lo _ hz)).elim
    · have eq : f w = f z := hi (Nat.add_left_cancel hc)
      have e' := he w
      rw [hm,eq,he] at e'
      exact congrArg d e'.symm

end Patch

section Cells

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {I A G Y M : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace Y]
    [Group G] [MeasurableSpace G] [MulAction G Y] [MeasurableSMul₂ G Y]
    {g : G → Basis I} {L : A → G} {a : ℝ} {p : Measure A} [IsProbabilityMeasure p]
    {v : (ℕ → A) → Y} {m : A → M} {E : Set A} {x : A}
    {n k l : ℕ} {u : Parameters} {hv : Measurable v} {S : Set (Fin n → A)}
    {F : Finset ℕ} {H : ℝ}
omit [MeasurableSpace Y] [MeasurableSpace G] [MeasurableSMul₂ G Y] in
theorem Patch.measurable [StandardBorelSpace A] {r : Survey (g ∘ position L) S a}
    (b : Patch E x r.report F H) (hs : S.Countable) : Measurable b.code := by
  have hv (w) : b.code w ≠ 0 ↔ w ∈ S := (b.valid w).trans (r.valid w)
  intro U _
  by_cases h : 0 ∈ U
  · apply MeasurableSet.of_compl
    apply Set.Countable.measurableSet
    apply hs.mono
    intro w hw
    exact (hv w).mp fun e => hw (show b.code w ∈ U by rwa [e])
  apply Set.Countable.measurableSet
  apply hs.mono
  intro w hw
  exact (hv w).mp fun e => h (e ▸ (show b.code w ∈ U from hw))

/-- The new label and the mask determine the old label, so every
nonempty fibre is still contained in its old relative cell. -/
theorem Patch.reading [StandardBorelSpace A] {r : Survey (g ∘ position L) S a}
    (b : Patch E x r.report F H)
    (ha : 1 ≤ a) (hg : Lifts g) (hm : Measurable m) (hf : E.Finite)
    (hs : S.Countable) (hs' : ∀ᵐ w ∂iid p, takeWord n w ∈ S)
    (ht : Annular g (position L '' S) (row p G hv k) u l a) :
    Reading I p L m E x b.code hv u k l := by
  have he := measurable_evidence hm (measurable_blank hf x) (b.measurable hs)
  have ho : ∀ᵐ z ∂(iid p).map (evidence m (blank E x) b.code), z.2.2 ≠ 0 := by
    rw [ae_map_iff he.aemeasurable (show MeasurableSet {z : Bundle A M ℕ n | z.2.2 ≠ 0}
      from (measurableSet_singleton (0 : ℕ)).compl.preimage measurable_snd.snd)]
    exact hs'.mono fun w hw => (b.valid _).mpr ((r.valid _).mpr hw)
  filter_upwards [ho] with z hz
  intro P hP hp
  obtain ⟨y₀,h₀⟩ := hP
  obtain ⟨w₀,hm₀,hb₀,_⟩ := hp y₀ h₀
  let c := g (position L (r.centre (r.report w₀)))
  have good (y : G) (hy : y ∈ P) : y ∈ position L '' S ∧ Close (radius a) c (g y) := by
    obtain ⟨w,hm',hw,rfl⟩ := hp y hy
    have hw' := (r.valid w).mp ((b.valid w).mp (hw ▸ hz))
    refine ⟨⟨w,hw',rfl⟩,?_⟩
    have h' := r.near w hw'
    rw [b.refine w w₀ (hw.trans hb₀.symm) (hm'.trans hm₀.symm)] at h'
    exact h'
  have hd := fun y hy => (good y hy).2
  refine ⟨fun j => (g (L j) : Square I),a • (↑c⁻¹ : Square I),
    fun y => plot a c (g y),?_,local_cube hg.inj ha c hd,
    ht.tests ha (fun y hy => (good y hy).1) c hd⟩
  intro y hy
  obtain ⟨w,hw,_,rfl⟩ := hp y hy
  exact ⟨w,hw,hg.signed L w c a⟩

end Cells

section Change

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
variable {A Y : Type*} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [MeasurableSpace Y] [MetricSpace Y] {v : (ℕ → A) → Y}
    {d c : (ℕ → A) → ℕ} {n : ℕ} {δ : ℝ}

/-- Coupled labels that disagree with probability at most half the
target error can use the same prediction rules. -/
theorem change_report (h : Probe.Predicts p v d n (δ/2)) (hδ : 0 < δ)
    {B : Set (ℕ → A)} (hb : (iid p).real B ≤ δ/2)
    (he : ∀ w ∉ B, c w = d w) : Probe.Predicts p v c n δ := by
  obtain ⟨f,hf,hm⟩ := h
  refine ⟨f,hf,?_⟩
  have hx (i : ℕ) : Probe.miss p v δ i (Probe.guess c i (f i)) ≤
      Probe.miss p v (δ/2) i (Probe.guess d i (f i)) + δ/2 := by
    refine le_trans ?_ (add_le_add le_rfl hb)
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro w hw
    by_cases h' : w ∈ B
    · exact Or.inr h'
    left
    have h₁ : Probe.guess c i (f i) w = Probe.guess d i (f i) w := by
      simp only [Probe.guess,he w h']
    have h₂ : δ ≤ dist (Probe.guess c i (f i) w) (v (tailSeq i w)) := hw
    rw [h₁] at h₂
    exact (half_le_self hδ.le).trans h₂
  apply (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hx i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linarith

end Change

section Lists

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
/-- Combine three lists. Charge only the one that was used, together
with two nats for the label of the list. -/
theorem three (i : ℕ) (X Y Z : Finset ℕ) :
    ∃ F : Finset ℕ, (F.card:ℝ) ≤ exp (i+1:ℝ) ∧
      ∀ c : ℕ, ∀ b : ℝ, b+2 ≤ (i:ℝ)+1 →
        (c ∈ X ∧ (X.card:ℝ) ≤ exp b ∨ c ∈ Y ∧ (Y.card:ℝ) ≤ exp b ∨
          c ∈ Z ∧ (Z.card:ℝ) ≤ exp b) → c ∈ F := by
  let s := exp ((i:ℝ)+1-2)
  let keep (W : Finset ℕ) := if (W.card:ℝ) ≤ s then W else ∅
  have hk (W) : ((keep W).card:ℝ) ≤ s := by
    unfold keep
    split
    · assumption
    · simpa using (exp_pos ((i:ℝ)+1-2)).le
  have cost (W V : Finset ℕ) : ((W ∪ V).card:ℝ) ≤ W.card + (V.card:ℝ) := by
    exact_mod_cast Finset.card_union_le W V
  refine ⟨keep X ∪ (keep Y ∪ keep Z),?_,?_⟩
  · calc
      _ ≤ _ := cost _ _
      _ ≤ s+(s+s) := add_le_add (hk _) ((cost _ _).trans (add_le_add (hk _) (hk _)))
      _ = s*3 := by ring
      _ ≤ s*exp 2 := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 2])
        (exp_pos _).le
      _ = _ := by unfold s; rw [← exp_add,sub_add_cancel]
  intro c b hb h
  have hi (W : Finset ℕ) (hm : c ∈ W ∧ (W.card:ℝ) ≤ exp b) : c ∈ keep W := by
    have hs : (W.card:ℝ) ≤ s := hm.2.trans (exp_le_exp.mpr (by linarith))
    simpa [keep,hs] using hm.1
  simp only [Finset.mem_union]
  exact h.imp (hi _) (fun h' => h'.imp (hi _) (hi _))

variable {Ω Y : Type*}

def fee (S B : Set Ω) (b K H : ℝ) (w : Ω) :=
  b + 2 + Sᶜ.indicator (fun _ => K) w + B.indicator (fun _ => H) w

theorem fee_low {S B : Set Ω} {b K H : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ K)
    (hh : 0 ≤ H) (w : Ω) :
    b+2 ≤ fee S B b K H w ∧ (w ∉ S → K+2 ≤ fee S B b K H w) ∧
      (w ∈ B → H+2 ≤ fee S B b K H w) := by
  have h₁ : 0 ≤ Sᶜ.indicator (fun _ => K) w := indicator_nonneg (fun _ _ => hk) _
  have h₂ : 0 ≤ B.indicator (fun _ => H) w := indicator_nonneg (fun _ _ => hh) _
  unfold fee
  refine ⟨by linarith,?_,?_⟩
  · intro hw
    rw [indicator_of_mem (mem_compl hw)]
    linarith
  · intro hw
    rw [indicator_of_mem hw]
    linarith

theorem packed {S B U : Set Ω} {b K H : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ K) (hh : 0 ≤ H)
    {c d : Ω → ℕ} {y : Ω → Y} {F D : Finset ℕ}
    (h : Short S d y b) (hF : (F.card:ℝ) ≤ exp K) (hD : (D.card:ℝ) ≤ exp H)
    (hs : ∀ w ∈ U, w ∉ B → c w = d w ∧ c w ∈ F)
    (he : ∀ w ∈ U, w ∈ B → c w ∈ D) :
    ListCost.Packed U y c (fee S B b K H) := by
  intro z i
  obtain ⟨T,hT,ht⟩ := h z
  obtain ⟨W,hW,hw⟩ := three i T F D
  refine ⟨W,hW,?_⟩
  intro w hu hy hf
  have hl := fee_low (S := S) (B := B) hb hk hh w
  by_cases hw' : w ∈ B
  · exact hw _ H ((hl.2.2 hw').trans hf.le) (Or.inr (Or.inr ⟨he w hu hw',hD⟩))
  obtain ⟨h₁,h₂⟩ := hs w hu hw'
  by_cases h' : w ∈ S
  · exact hw _ b (hl.1.trans hf.le) (Or.inl ⟨h₁.symm ▸ ht _ h' hy,hT⟩)
  exact hw _ K ((hl.2.1 h').trans hf.le) (Or.inr (Or.inl ⟨h₂,hF⟩))

end Lists

section Bill

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
variable {Ω Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b K H : ℝ} {U S B : Set Ω} {c d : Ω → ℕ} {y : Ω → Y}

theorem pay (hb : 0 ≤ b) (hk : 0 ≤ K) (hh : 0 ≤ H)
    (hs : MeasurableSet S) (hB : MeasurableSet B)
    (hu : ∀ᵐ w ∂μ, w ∈ U) (hU : MeasurableSet U)
    (hp : ListCost.Packed U y c (fee S B b K H)) {q : ℝ}
    (hq : b+2 + μ.real Sᶜ * K + μ.real B * H ≤ q) :
    ListCost.Small μ y c q := by
  have h0 (w) : 0 ≤ fee S B b K H w :=
    (show 0 ≤ b+2 by linarith).trans (fee_low hb hk hh w).1
  refine ⟨fee S B b K H,U,hp,fun w _ => h0 w,?_,hU,hu,?_⟩
  · exact (measurable_const.add (measurable_const.indicator hs.compl)).add
      (measurable_const.indicator hB)
  have i₁ := integrable_const (μ := μ) (b+2)
  have i₂ := (integrable_const (μ := μ) K).indicator hs.compl
  have i₃ := (integrable_const (μ := μ) H).indicator hB
  have h₁₂ : Integrable (fun w => b+2 + Sᶜ.indicator (fun _ => K) w) μ := i₁.add i₂
  have hl : Integrable (fee S B b K H) μ := h₁₂.add i₃
  refine (ofReal_integral_eq_lintegral_ofReal hl (ae_of_all μ h0)).symm.le.trans
    (ENNReal.ofReal_le_ofReal ?_)
  unfold fee
  rw [integral_add h₁₂ i₃,integral_add i₁ i₂,integral_const,probReal_univ,one_smul,
    integral_indicator_const _ hs.compl,integral_indicator_const _ hB,smul_eq_mul,smul_eq_mul]
  exact hq

variable {A : Type*} {n : ℕ} {E : Set A} {x : A} {r : (Fin n → A) → ℕ}
    {F : Finset ℕ} {f : Ω → Fin n → A}

theorem Patch.small (p : Patch E x r F H)
    {b K : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ K) (hh : 0 ≤ H)
    (hs : MeasurableSet S) (hr : Measurable (r ∘ f)) (h0 : ∀ᵐ w ∂μ, (r ∘ f) w ≠ 0)
    (h : Short S (r ∘ f) y b) (hF : (F.card:ℝ) ≤ exp K) {q : ℝ}
    (hq : b+2 + μ.real Sᶜ * K + μ.real {w | (r ∘ f) w ∉ F} * (n*H) ≤ q) :
    ListCost.Small μ y (p.code ∘ f) q := by
  have hi : MeasurableSet {w | (r ∘ f) w ≠ 0} := hr (measurableSet_singleton _).compl
  refine pay hb hk (by positivity) hs (hr F.measurableSet.compl) h0 hi
    (packed hb hk (by positivity) h hF p.size ?_ ?_) hq
  · intro w _ hw
    have hw' : r (f w) ∈ F := not_not.mp hw
    exact ⟨p.same _ hw',by simpa [Function.comp_def,p.same _ hw'] using hw'⟩
  exact fun w hw hn => p.other _ hw hn

end Bill

end LocalTest.Masked.Typical
end
