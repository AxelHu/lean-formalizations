import Jets.Lifts

/-! # The minor criterion for a projective lift -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Jets
open LocalTest.Masked.Atlas

section Returns

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p]

omit [StandardBorelSpace A] in
/-- Marginal stationarity suffices for subsequential compactness
along a predetermined sequence. No mixing or moment is required. -/
theorem returns {I : Type*} [Fintype I] {Z : (ℕ → A) → I → ℝ}
    (p : Measure A) [IsProbabilityMeasure p] (hZ : Measurable Z) (k : ℕ → ℕ) :
    ∀ᵐ a ∂iid p, ∃ x : I → ℝ, ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (fun i ↦ Z (tailSeq (k (j i)) a)) atTop (𝓝 x) := by
  let S := fun n : ℕ ↦ Z ⁻¹' (closedBall 0 n)ᶜ
  have hm (n : ℕ) : MeasurableSet (S n) := hZ isClosed_closedBall.measurableSet.compl
  have hS : Antitone S := fun _ _ h ↦ preimage_mono
    (compl_subset_compl.mpr (closedBall_subset_closedBall (Nat.cast_le.mpr h)))
  have he : (⋂ n, S n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨n,hn⟩ := exists_nat_gt (dist (Z a) 0)
    exact (mem_iInter.mp ha n) (mem_closedBall.mpr hn.le)
  refine ae_iff.mpr ?_
  refine le_antisymm ?_ (zero_le _)
  rw [← measure_empty (μ := iid p),← he,hS.measure_iInter
    (fun n ↦ (hm n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  refine le_iInf fun n ↦ ?_
  let E := fun l : ℕ ↦ ⋂ i ≥ l, tailSeq (k i) ⁻¹' S n
  have hE : Monotone E := by
    intro l m hl a ha
    exact mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp ha i (hl.trans hi)
  apply le_trans (b := iid p (⋃ l, E l))
  · refine measure_mono ?_
    intro a ha
    by_contra h
    have hf : ∃ᶠ i : ℕ in atTop, Z (tailSeq (k i) a) ∈ closedBall 0 (n:ℝ) := by
      intro h'
      obtain ⟨l,hl⟩ := eventually_atTop.mp h'
      exact h (mem_iUnion.mpr ⟨l,mem_iInter₂.mpr hl⟩)
    obtain ⟨x,_,j,hj,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq' hf
    exact ha ⟨x,j,hj,ht⟩
  rw [hE.measure_iUnion]
  refine iSup_le fun l ↦ ?_
  apply le_trans _ (le_of_eq ((shift_law p (k l)).measure_preimage (hm n).nullMeasurableSet))
  exact measure_mono fun a ha ↦ mem_iInter₂.mp ha l le_rfl

end Returns

section Rates

variable {I X : Type*} [Fintype I] [MeasurableSpace X]
    {μ : Measure X} {u : ℕ → X → I → ℝ} {τ ρ C : ℝ} {k : ℕ → ℕ}

lemma choose_rate (hC : 0 ≤ C) : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ C*τ < 1 := by
  refine ⟨1/(C+2),by positivity,(div_lt_one (by positivity)).mpr (by linarith),?_⟩
  rw [← mul_div_assoc,div_lt_one (by positivity)]
  linarith

theorem power_rate (hk : Tendsto k atTop atTop) (ht : 0 < τ)
    (hp : 0 ≤ ρ) (hu : ρ < 1)
    (h : ∀ᵐ x ∂μ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ‖u i x‖ ≤ ρ^(k i) * B) :
    Resolves μ u (fun i ↦ τ^(k i)) := by
  intro e
  obtain ⟨m,he,hm⟩ := ((eventually_gt_atTop e).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hp hu).eventually
      (gt_mem_nhds (pow_pos ht e)))).exists
  change ρ^m < τ^e at hm
  refine ⟨m,he,?_⟩
  filter_upwards [h] with x hx
  obtain ⟨B,hb,hx⟩ := hx
  have ht' := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one (pow_pos ht e)).mpr hm)
  have hl := (ht'.comp hk).mul_const (B^m)
  rw [zero_mul] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hl
  filter_upwards [hx] with i hi
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi _) (by positivity)).trans_eq ?_
  simp only [Function.comp_apply,div_pow,mul_pow,← pow_mul]
  rw [Nat.mul_comm (k i) m,Nat.mul_comm (k i) e]
  ring

lemma inverse_rate (hk : Tendsto k atTop atTop) (ht : 0 < τ)
    (hC : 0 ≤ C) (hτ : C*τ < 1)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ᶠ i in atTop, a i ≤ C^(k i)) :
    Tendsto (fun i ↦ a i * τ^(k i)) atTop (𝓝 0) := by
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hC ht.le) hτ).comp hk
  refine squeeze_zero' (Eventually.of_forall fun i ↦ mul_nonneg (ha i) (by positivity)) ?_ hl
  filter_upwards [hb] with i hi
  exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (mul_pow _ _ _).symm

end Rates

section Products

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p]

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {Z : (ℕ → A) → I → ℝ} {F : Lift I V} {a : ℕ → A}
    {B : ℕ → V ≃L[ℝ] V} {C ρ : ℝ}

/-- Normalize each product by its actual action on the tail.
Only a bound on the indicated two-row minors is required. -/
def minor (F : Lift I V) (T : V ≃L[ℝ] V) (z w : V) :=
  F.den (T w) • F.read (T z) - F.den (T z) • F.read (T w)

def represents (F : Lift I V) (T : V ≃L[ℝ] V) (x y : I → ℝ) : Prop :=
  ∃ c : ℝ, T (F.up x) = c • F.up y

structure Along (p : Measure A) [IsProbabilityMeasure p]
    (F : Lift I V) (Z : (ℕ → A) → I → ℝ) (a : ℕ → A) (B : ℕ → V ≃L[ℝ] V)
    (C ρ : ℝ) : Prop where
  preserve : ∀ n, F.Preserves (B n)
  anchor : ∀ n, B n (F.up (Z (tailSeq n a))) = F.up (Z a)
  action : ∀ n, ∀ᵐ b ∂iid p, represents F (B n) (Z b) (Z (Probe.splice n (a,b)))
  back : ∀ᶠ n in atTop, ‖(B n).symm.toContinuousLinearMap‖ ≤ C^n
  area : ∀ᶠ n in atTop, ∀ z w : V, ‖minor F (B n) z w‖ ≤ ρ^n * ‖z‖ * ‖w‖

omit [StandardBorelSpace A] in
lemma Along.act (h : Along p F Z a B C ρ) (n : ℕ) :
    ∀ᵐ b ∂iid p, F.displacement (B n) (Z a) (Z b) =
      F.denominator (B n) (Z b) • (Z (Probe.splice n (a,b)) - Z a) := by
  filter_upwards [h.action n] with b hb
  obtain ⟨c,hc⟩ := hb
  rw [Lift.displacement,Lift.denominator,hc,map_smul,map_smul,F.out,F.one,
    smul_eq_mul,mul_one,smul_sub]

omit [StandardBorelSpace A] in
theorem Along.small (h : Along p F Z a B C ρ)
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) (hr : 0 ≤ ρ)
    {x : I → ℝ} (hx : Tendsto (fun i ↦ Z (tailSeq (t i) a)) atTop (𝓝 x)) (z : I → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ᶠ i in atTop, ‖F.displacement (B (t i)) (Z a) z‖ ≤ ρ^(t i) * D := by
  have hu := (F.diff.continuous.tendsto _).comp hx
  obtain ⟨D,hD⟩ := hu.norm.isBoundedUnder_le.eventually_le
  refine ⟨‖F.up z‖ * max D 0,by positivity,?_⟩
  filter_upwards [ht.eventually h.area,hD] with i hi h₁
  have hf := hi (F.up z) (F.up (Z (tailSeq (t i) a)))
  rw [minor,h.anchor,F.one,one_smul,F.out,mul_assoc] at hf
  exact hf.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h₁.trans (le_max_left _ _)) (norm_nonneg _)) (by positivity))

end Products

section Flight

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p]

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {Z : (ℕ → A) → I → ℝ} {F : Lift I V} {a : ℕ → A}
    {B : ℕ → V ≃L[ℝ] V} {C ρ : ℝ}

def Fast (p : Measure A) [IsProbabilityMeasure p] (F : Lift I V)
    (Z : (ℕ → A) → I → ℝ) : Prop :=
  ∀ᵐ a ∂iid p, ∃ (B : ℕ → V ≃L[ℝ] V) (C ρ : ℝ),
    0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Along p F Z a B C ρ

omit [StandardBorelSpace A] in
/-- The independent input after a prefix may be unbounded.
Only the original sample has to return to some compact set. -/
theorem charts (hZ : Measurable Z) (h : Fast p F Z) : Charts p F.coordinates Z Z := by
  intro k hk
  filter_upwards [returns p hZ k,h] with a ha h₁
  obtain ⟨x,j,hj,hx⟩ := ha
  obtain ⟨B,C,ρ,hC,hp,hu,H⟩ := h₁
  obtain ⟨τ,ht,hl,hτ⟩ := choose_rate hC
  let n := k ∘ j
  have hn : Tendsto n atTop atTop := hk.tendsto_atTop.comp hj.tendsto_atTop
  have ht' := (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hl).comp hn
  refine ⟨j,fun i ↦ F.denominator (B (n i)),fun i ↦ F.displacement (B (n i)) (Z a),
    fun i ↦ τ^(n i),hj,fun i ↦ pow_pos ht _,ht',fun _ ↦ F.den_mem _,
    fun _ ↦ F.diff_mem _ _,?_,?_,fun i ↦ H.act _⟩
  · exact power_rate hn ht hp hu (Eventually.of_forall (H.small hn hp hx))
  have ha' : Tendsto (fun i ↦ (B (n i)).symm (F.up (Z a))) atTop (𝓝 (F.up x)) := by
    refine ((F.diff.continuous.tendsto _).comp hx).congr' ?_
    filter_upwards with i
    exact ((B (n i)).symm_apply_eq.mpr (H.anchor (n i)).symm).symm
  exact Lift.reach (fun i ↦ H.preserve (n i)) (fun i ↦ pow_pos ht _) ht'
    (inverse_rate hn ht hC hτ (fun _ ↦ norm_nonneg _) (hn.eventually H.back)) ha' (F.one x)

theorem fast_null [FiniteDimensional ℝ V] (hZ : Measurable Z)
    (hd : F.Total ((iid p).map Z)) (h : Fast p F Z)
    {U : Set (I → ℝ)} (hU : IsOpen U) (hC : IsPreconnected U) :
    AnalyticNull ((iid p).map Z) U :=
  charts_null hZ hZ (F.test hd) (charts hZ h) hU hC

end Flight

end LocalTest.Masked.Jets
end
