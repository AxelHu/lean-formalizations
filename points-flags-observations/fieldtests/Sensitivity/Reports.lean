import Sensitivity.Excision

/-! # Paying for a survey given the mask and the minor profile -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Sensitivity

section Offset

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
open Matrix
variable {I : Type*} [Fintype I] [LinearOrder I]
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p] {T : Set A}
    {P : ∀ n, (Fin n → A) → Basis I} {F : (ℕ → A) → Basis I}
def symbol (T : Set A) (P : ∀ n, (Fin n → A) → Basis I)
    (e : (I → ℤ) → ℕ) (n : ℕ) := e ∘ grid 1 ∘ measured T P n

def residualTag (T : Set A) (P : ∀ n, (Fin n → A) → Basis I)
    (F : (ℕ → A) → Basis I) (n : ℕ) (w : ℕ → A) :=
  tags (triangle P F n w) - grid 1 (measured T P n (takeWord n w))

theorem offset (h : Adapted p P F) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T) :
    Controlled (iid p) (fun b n w =>
      (∀ i, |(residualTag T P F n w i : ℝ)| ≤ b) ∧
      Fits b (F w * scales (tags (triangle P F n w))) (P n (takeWord n w))) := by
  apply ((clean h hT ht).both (h.tight hT ht)).lift
  intro b _
  refine ⟨b+1,?_⟩
  rintro n w ⟨hu,hf⟩ c hc
  refine ⟨?_,hf.weaken (by linarith)⟩
  intro i
  let u := measured T P n (takeWord n w) i
  let v := diagLog (triangle P F n w) i
  have he : |u-v| ≤ b := hu.2 i
  change |((⌊v⌋ - ⌊u/1⌋ : ℤ) : ℝ)| ≤ c
  rw [div_one,Int.cast_sub,abs_le]
  constructor <;> linarith [abs_le.mp he,Int.floor_le u,Int.floor_le v,
    Int.lt_floor_add_one u,Int.lt_floor_add_one v]

omit [MeasurableSpace A] [StandardBorelSpace A] in
theorem restore_tags {e : (I → ℤ) → ℕ} (he : Function.Injective e)
    (T : Set A) (P : ∀ n, (Fin n → A) → Basis I) (F : (ℕ → A) → Basis I)
    (n : ℕ) (w : ℕ → A) :
    residualTag T P F n w + Function.invFun e (symbol T P e n (takeWord n w)) =
      tags (triangle P F n w) := by
  rw [symbol,Function.comp_apply,Function.comp_apply,Function.leftInverse_invFun he]
  exact sub_add_cancel _ _

end Offset

section Lists

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
open Matrix
variable {I : Type*} [Fintype I] [LinearOrder I]
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p] {T : Set A}
    {P : ∀ n, (Fin n → A) → Basis I} {F : (ℕ → A) → Basis I}
variable {Y : Type*} {v : (ℕ → A) → Y} {R : Y → Basis I} {e : (I → ℤ) → ℕ}
    {a : ℕ → ℝ} {l : ℕ → ℕ} {C β σ : ℝ}
/-- The short list is now conditional on the observation and one
coarse finite-word statistic. Only the residual tag must fit in the
small coordinate box used to count survey centres. -/
theorem survey_lists (h : Adapted p P F) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hr : ∀ᵐ w ∂iid p, F w = R (v w)) (he : Function.Injective e)
    (hl : Scale.Slow l) (hc : 0 < C) (ha : ∀ j, 1 ≤ a j)
    (hk : ∀ j, log (a j) ≤ C*(j+1:ℝ)) (hb : 0 < β) (hs : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : Survey (P n) (words T n) (a (l n)),
      ∃ U : Set (ℕ → A), MeasurableSet U ∧ (iid p).real Uᶜ ≤ σ ∧
        Short U (r.report ∘ takeWord n)
          (fun w => (v w,symbol T P e n (takeWord n w))) (n*β) := by
  let ε := β / price I
  have hp := price_pos I
  have hε : 0 < ε := div_pos hb hp
  have hw : Controlled (iid p) (fun _ n w =>
      takeWord n w ∈ words T n ∧ F w = R (v w)) :=
    Controlled.of_ae (fun n => (words_ae ht n).and hr)
  obtain ⟨b,_,hz⟩ := ((offset h hT ht).both hw) σ hs
  filter_upwards [mesh I hl hc ha hk hε,grows hε b] with n hn hb'
  intro r
  obtain ⟨U,hU,hu,hu'⟩ := hz n
  refine ⟨U,hU,hu,?_⟩
  rintro ⟨y,s⟩
  let V := {w | w ∈ U ∧ (v w,symbol T P e n (takeWord n w)) = (y,s)}
  let Z := fun j => R y * scales (j + Function.invFun e s)
  obtain ⟨D,hD,hd⟩ := r.count (ha _) hn.1 hn.2.2 hn.2.1 (takeWord n)
    (residualTag T P F n) Z V (fun w h' => (hu' w h'.1 _ hb').2.1)
    (fun w h' => (hu' w h'.1 _ hb').1.1) (by
      rintro w ⟨h',hw'⟩
      have hh := hu' w h' _ hb'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hw'
      unfold Z
      rw [restore_tags he,← hh.2.2]
      exact hh.1.2)
  refine ⟨D,?_,fun w hw' hy => hd w ⟨hw',hy⟩⟩
  refine (hD.trans (Atlas.cost (by positivity : 0 ≤ n * ε) hn.1)).trans_eq ?_
  congr 1
  unfold ε
  field_simp

end Lists

section Conditional

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {Ω C D P Q X Y U V : Type*} [MeasurableSpace Ω] {r : Measure Ω} [IsProbabilityMeasure r]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace P] [StandardBorelSpace P] [Nonempty P]
    [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    {c : Ω → C} {d : Ω → D} {a : Ω → P} {b : Ω → Q}
    {x : Ω → X} {y : Ω → Y} {u : Ω → U} {v : Ω → V}
/-- Pay for a report D over a mask P. The costly symbol B can be sent
conditionally on the same mask. The information term only involves
the joint prefix report, even if the mask has infinite entropy. -/
theorem conditional_bill (r : Measure Ω) [IsProbabilityMeasure r]
    (hc : Measurable c) (ha : Measurable a) (hd : Measurable d)
    (hb : Measurable b) (hy : Measurable y) :
    entropy r (fun w => (c w,a w)) d ≤ excess r c (fun w => (a w,d w)) y +
      (entropy r a b + entropy r (fun w => (((c w,a w),y w),b w)) d) := by
  rw [entropy_refine (hc.prodMk ha) hy hd,swap_cost hc (ha.prodMk hd) hy,
    chain_cost hc hy ha hd]
  apply add_le_add le_add_self
  exact (spend r ((hc.prodMk ha).prodMk hy) hd hb).trans
    (add_le_add (decrease ha hb ((hc.prodMk ha).prodMk hy)
      measurable_fst.snd (ae_of_all _ fun _ => rfl)) le_rfl)

/-- The report can be charged to exactly the same finite conditioning
as the shell tests. -/
theorem conditional_cover (r : Measure Ω) [IsProbabilityMeasure r]
    (hc : Measurable c) (ha : Measurable a) (hd : Measurable d)
    (hb : Measurable b) (hy : Measurable y)
    {f : Y → C × P} (hf : Measurable f) (he : ∀ᵐ w ∂r, f (y w) = (c w,a w)) :
    entropy r y b ≤ entropy r (fun w => (c w,a w)) d +
      entropy r (fun w => (c w,a w,d w)) b := by
  apply (decrease (hc.prodMk ha) hb hy hf he).trans
  apply (spend r (hc.prodMk ha) hb hd).trans
  exact add_le_add le_rfl (decrease (hc.prodMk (ha.prodMk hd)) hb
    ((hc.prodMk ha).prodMk hd) (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd)) (ae_of_all _ fun _ => rfl))

end Conditional

section Size

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
theorem settings {ε H : ℝ} (hε : 0 < ε) (hh : 0 ≤ H) :
    ∃ β σ : ℝ, 0 < β ∧ 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ListCost.overhead 1 / (ε/4) ≤ n ∧ n*β+2 + σ*(n*H) ≤ n*(ε/8) := by
  let β := ε/32
  let σ := β/(H+1)
  have hb : 0 < β := by unfold β; positivity
  have hs : 0 < σ := by unfold σ; positivity
  have hx : σ*(H+1) = β := div_mul_cancel₀ _ (by positivity)
  have hy : σ*H ≤ β := by linarith
  refine ⟨β,σ,hb,hs,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (ListCost.overhead 1 / (ε/4))),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2 / β))] with n h₁ h₂
  have hr := (div_le_iff₀ hb).mp h₂
  have hn := Nat.cast_nonneg (α := ℝ) n
  refine ⟨h₁,?_⟩
  have hh' := mul_le_mul_of_nonneg_left hy hn
  unfold β at *
  linarith

theorem tag_info {G M Y : Type*} [Group G] [MeasurableSpace G] [StandardBorelSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace M] [StandardBorelSpace M]
    [Subsingleton M] [Nonempty M] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MulAction G Y] [MeasurableSMul₂ G Y]
    {L : A → G} {m : A → M} {v : (ℕ → A) → Y} {s : ℝ}
    {d : (Fin n → A) → ℕ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (ht : Measurable t) (hd : Measurable d) :
    excess (iid p) (marks m) (fun w => (maskWord t n w,d (takeWord n w))) v ≤
      n • ENNReal.ofReal s := by
  have hc := measurable_marks hm
  have hx : Measurable (fun w => (maskWord t n w,d (takeWord n w))) :=
    (measurable_maskWord ht n).prodMk (hd.comp (measurable_takeWord n))
  rw [← hi,← word_total hL hm hv he,swap_cost hc hx hv,swap_cost hc (measurable_takeWord n) hv]
  exact post_cost hc hv (measurable_takeWord n) hx
    (((packet_meas ht _).prodMk hd).comp measurable_snd) (ae_of_all _ fun _ => rfl)

end Size

section ChargeMask

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
variable {E : Set A} {x : A} {H : ℝ}
variable {M Y : Type*} [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {v : (ℕ → A) → Y} {d b : (Fin n → A) → ℕ} {m : A → M}
omit [Nonempty M] [Nonempty Y] in
/-- A rare sample costs at most the completions of the erased word.
Conditioning includes only the *finite* prefix mask. -/
theorem patch_cost {ε β σ : ℝ} {S : Set (ℕ → A)}
    (hm : Measurable m) (hv : Measurable v) (hd : Measurable d) (hb : Measurable b)
    (hH : Price E H) (hx : x ∈ E) (hε : 0 < ε) (hβ : 0 < β)
    (hS : MeasurableSet S) (hs : (iid p).real Sᶜ ≤ σ)
    (h : Short S (d ∘ takeWord n) (fun w => (v w,b (takeWord n w))) (n*β))
    (hc : ListCost.overhead 1 / (ε/4) ≤ n ∧ n*β+2 + σ*(n*H) ≤ n*(ε/8)) :
    entropy (iid p) (fun w => (((marks m w,maskWord (blank E x) n w),v w),b (takeWord n w)))
      (d ∘ takeWord n) ≤ n • ENNReal.ofReal (ε/2) := by
  have hh := hH.cost
  have ht := measurable_maskWord (measurable_blank hH.finite x) n
  have hf := (((measurable_marks hm).prodMk ht).prodMk hv).prodMk
    (hb.comp (measurable_takeWord n))
  apply ListCost.Small.rate hf (hd.comp (measurable_takeWord n)) hε hc.1
  refine pay_rare (by positivity) (by positivity) hS
    (Short.side h (fun z => (z.1.2,z.2)) (fun _ => rfl))
    (Short.side (hH.whole hx d) (fun z => z.1.1.2) (fun _ => rfl)) ?_
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ n*H)) _).trans hc.2

end ChargeMask

end LocalTest.Masked.Sensitivity
end
