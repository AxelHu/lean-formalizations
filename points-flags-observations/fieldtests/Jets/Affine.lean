import Jets.Products

/-! # Affine points and direct linear contraction -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Jets
open LocalTest.Masked.Atlas

section Plain

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p]

variable {I : Type*} [Fintype I] {Z : (ℕ → A) → I → ℝ}
    {G : Type*} [Group G] [MulAction G (I → ℝ)] {L : A → G}
    {D : G → (I → ℝ) ≃L[ℝ] (I → ℝ)}

/-- Affine functions on Euclidean coordinates. -/
def plain (I : Type*) [Fintype I] : Lift I (ℝ × (I → ℝ)) where
  up x := (1,x)
  den := ContinuousLinearMap.fst _ _ _
  read := ContinuousLinearMap.snd _ _ _
  diff := (differentiable_const _).prodMk differentiable_id
  one _ := rfl
  out _ := rfl

theorem affine_mem (T : (I → ℝ) ≃L[ℝ] (I → ℝ)) (x : I → ℝ) (l : I) :
    (fun z ↦ T (z-x) l) ∈ (plain I).coordinates := by
  let u := (plain I).read - (plain I).den.smulRight x
  refine ⟨(ContinuousLinearMap.proj l).comp (T.toContinuousLinearMap.comp u),?_⟩
  funext z
  change T (z - (1:ℝ) • x) l = _
  rw [one_smul]

lemma plain_one (I : Type*) [Fintype I] : (fun _ : I → ℝ ↦ (1:ℝ)) ∈ (plain I).coordinates :=
  ⟨(plain I).den,rfl⟩

lemma contract_tail {k : ℕ → ℕ} {ρ : ℝ}
    {V : ℕ → (I → ℝ) ≃L[ℝ] (I → ℝ)} {z : ℕ → I → ℝ} {x : I → ℝ}
    (hz : Tendsto z atTop (𝓝 x))
    (h : ∀ᶠ i in atTop, ‖(V i).toContinuousLinearMap‖ ≤ ρ^(k i)) (y : I → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ‖V i (y-z i)‖ ≤ ρ^(k i) * B := by
  obtain ⟨B,hB⟩ := ((tendsto_const_nhds (x := y)).sub hz).norm.isBoundedUnder_le.eventually_le
  refine ⟨max B 0,le_max_right _ _,?_⟩
  filter_upwards [h,hB] with i hi ht
  exact ((V i).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul hi (ht.trans (le_max_left _ _)) (norm_nonneg _) ((norm_nonneg _).trans hi))

lemma probe_preimage {V : ℕ → (I → ℝ) ≃L[ℝ] (I → ℝ)}
    {z : ℕ → I → ℝ} {x : I → ℝ} {t : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 x)) (ht : ∀ i, 0 < t i)
    (h : Tendsto (fun i ↦ ‖(V i).symm.toContinuousLinearMap‖ * t i) atTop (𝓝 0))
    (v : I → ℝ) :
    Reaches (fun _ _ ↦ 1) (fun i y ↦ V i (y-z i)) t v := by
  let u := fun i ↦ (V i).symm (t i • v)
  have hu : Tendsto u atTop (𝓝 0) := by
    have hu' := h.mul_const ‖v‖
    rw [zero_mul] at hu'
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun i ↦ norm_nonneg _) ?_ hu'
    filter_upwards with i
    apply ((V i).symm.toContinuousLinearMap.le_opNorm _).trans
    rw [norm_smul,Real.norm_of_nonneg (ht i).le,mul_assoc]
  refine ⟨_,(hz.add hu).isCompact_insert_range,1,zero_lt_one,?_⟩
  filter_upwards with i
  refine ⟨_,Set.mem_insert_of_mem _ (Set.mem_range_self i),by simp,?_⟩
  simp [u]

end Plain

section Point

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p]

variable {I : Type*} [Fintype I] {Z : (ℕ → A) → I → ℝ}
    {G : Type*} [Group G] [MulAction G (I → ℝ)] {L : A → G}
    {D : G → (I → ℝ) ≃L[ℝ] (I → ℝ)}

def centre (L : A → G) (a : ℕ → A) (n : ℕ) := position L (takeWord n a)

def Shrink (p : Measure A) [IsProbabilityMeasure p] (L : A → G)
    (D : G → (I → ℝ) ≃L[ℝ] (I → ℝ)) : Prop :=
  ∀ᵐ a ∂iid p, ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    (∀ᶠ n in atTop, ‖(D (centre L a n)).symm.toContinuousLinearMap‖ ≤ C^n) ∧
    (∀ᶠ n in atTop, ‖(D (centre L a n)).toContinuousLinearMap‖ ≤ ρ^n)

def AffineAction (D : G → (I → ℝ) ≃L[ℝ] (I → ℝ)) : Prop :=
  ∀ (g : G) (x y : I → ℝ), g • x - g • y = D g (x-y)

omit [StandardBorelSpace A] [Fintype I] in
theorem splice_action
    (he : ∀ᵐ a ∂iid p, Z a = L (a 0) • Z (tailSeq 1 a)) (hd : AffineAction D) :
    ∀ᵐ a ∂iid p, ∀ n : ℕ, ∀ᵐ b ∂iid p,
      D (centre L a n) (Z b - Z (tailSeq n a)) = Z (Probe.splice n (a,b)) - Z a := by
  apply ae_all_iff.mpr
  intro n
  have h := Measure.ae_ae_of_ae_prod ((Probe.splice_law p n).quasiMeasurePreserving.ae
    (equivariant_word he n))
  filter_upwards [h,equivariant_word he n] with a ha ha'
  filter_upwards [ha] with b hb
  rw [keep,Probe.after_splice] at hb
  rw [hb,ha',hd]
  rfl

omit [StandardBorelSpace A] in
theorem affine_charts (hZ : Measurable Z)
    (he : ∀ᵐ a ∂iid p, Z a = L (a 0) • Z (tailSeq 1 a))
    (hd : AffineAction D) (hs : Shrink p L D) :
    Charts p (plain I).coordinates Z Z := by
  intro k hk
  filter_upwards [returns p hZ k,hs,splice_action he hd] with a ha h₁ hx
  obtain ⟨x,j,hj,hz⟩ := ha
  obtain ⟨C,ρ,hC,hp,hu,hi,hf⟩ := h₁
  obtain ⟨τ,ht,hl,hτ⟩ := choose_rate hC
  let n := k ∘ j
  have hn : Tendsto n atTop atTop := hk.tendsto_atTop.comp hj.tendsto_atTop
  let T := fun i ↦ D (centre L a (n i))
  let y := fun i ↦ Z (tailSeq (n i) a)
  refine ⟨j,fun _ _ ↦ 1,fun i z ↦ T i (z-y i),fun i ↦ τ^(n i),hj,
    fun i ↦ pow_pos ht _,(tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hl).comp hn,
    fun _ ↦ plain_one _,fun _ ↦ affine_mem _ _,?_,?_,?_⟩
  · exact power_rate hn ht hp hu (Eventually.of_forall
      (contract_tail (V := T) hz (hn.eventually hf)))
  · exact probe_preimage (V := T) hz (fun i ↦ pow_pos ht _)
      (inverse_rate hn ht hC hτ (fun _ ↦ norm_nonneg _) (hn.eventually hi))
  intro i
  filter_upwards [hx (n i)] with b hb
  rw [one_smul]
  exact hb

/-- The unmarked law determines the exceptional event. No
quantitative polynomial, hyperplane or ball estimate enters. -/
theorem affine_null (hZ : Measurable Z)
    (he : ∀ᵐ a ∂iid p, Z a = L (a 0) • Z (tailSeq 1 a))
    (hd : AffineAction D) (hs : Shrink p L D)
    (ht : (plain I).Total ((iid p).map Z))
    {U : Set (I → ℝ)} (hU : IsOpen U) (hC : IsPreconnected U) :
    AnalyticNull ((iid p).map Z) U :=
  charts_null hZ hZ ((plain I).test ht) (affine_charts hZ he hd hs) hU hC

end Point

end LocalTest.Masked.Jets
end
