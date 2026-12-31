import FirstCut.Grid

/-! # Exact law of a visible prefix and point -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Directions
open LocalTest.Masked.FirstCut

section Joint

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {M Ω W Y : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M]
    [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {r : Measure Ω} [IsProbabilityMeasure r]
    {c : Ω → M} {v : Ω → Y} {a : Ω → W}

/-- Remove the one-point conditioning alphabet at the level of the
actual KL divergence. -/
theorem bare_joint (hc : Measurable c) (ha : Measurable a) (hv : Measurable v) :
    klDiv (r.map (fun x ↦ (a x,v x))) ((r.map a).prod (r.map v)) = excess r c a v := by
  let m := Classical.arbitrary M
  have e : (posterior r c v).comap (Prod.fst : M × W → M) measurable_fst =
      Kernel.const _ (r.map v) := by
    ext z s
    rw [Kernel.comap_apply,Kernel.const_apply,singleton_posterior hv hc]
  let F := Prod.map (Prod.snd : M × W → W) (id : Y → Y)
  let B := fun z : W × Y ↦ ((m,z.1),z.2)
  have hf : MeasurableEmbedding F := by
    refine MeasurableEmbedding.of_measurable_inverse
      (measurable_snd.prodMap measurable_id) ?_ (g := B)
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) ?_
    · rw [show range F = univ from Set.eq_univ_of_forall (fun z ↦ ⟨B z,rfl⟩)]
      exact MeasurableSet.univ
    intro z
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl
  unfold excess
  rw [e,Measure.compProd_const,← embed_kl hf]
  unfold F
  rw [Measure.map_map (measurable_snd.prodMap measurable_id) ((hc.prodMk ha).prodMk hv),
    ← Measure.map_prod_map _ _ measurable_snd measurable_id,Measure.map_id]
  have hc' : (r.map (fun x ↦ (c x,a x))).map Prod.snd = r.map a :=
    Measure.snd_map_prodMk hc
  rw [hc']
  rfl

end Joint

section WordLaw

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A : Type*} [MeasurableSpace A] {n : ℕ} {p : Measure A} [IsProbabilityMeasure p]

def wordsLaw (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :=
  (iid p).map (takeWord n)

instance words_probability (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    IsProbabilityMeasure (wordsLaw p n) :=
  Measure.isProbabilityMeasure_map (measurable_takeWord n).aemeasurable

lemma coordinate (p : Measure A) [IsProbabilityMeasure p] (i : Fin n) :
    (wordsLaw p n).map (fun w ↦ w i) = p := by
  unfold wordsLaw
  rw [Measure.map_map (measurable_pi_apply i) (measurable_takeWord n)]
  have he := congrArg (fun μ : Measure (ℕ → A) ↦ μ.map first) (tail_stationary p i.val)
  dsimp only at he
  rw [Measure.map_map measurable_first (measurable_tailSeq i.val),first_law] at he
  have hh : (fun f : Fin n → A ↦ f i) ∘ takeWord n = first ∘ tailSeq i.val := by
    funext w
    simp [takeWord,first,tailSeq]
  rwa [hh]

theorem word_property {P : A → Prop} (h : ∀ᵐ a ∂p, P a) (n : ℕ) :
    ∀ᵐ w ∂wordsLaw p n, ∀ i, P (w i) := by
  rw [ae_all_iff]
  intro i
  apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
  rw [coordinate]
  exact h

variable {e : A → ℝ}

lemma word_sum (he : Measurable e) (hi : Integrable e p) (n : ℕ) :
    Integrable (fun w ↦ ∑ i, e (w i)) (wordsLaw p n) ∧
      (∫ w, ∑ i, e (w i) ∂wordsLaw p n) = n * ∫ a, e a ∂p := by
  have hh (i : Fin n) : Integrable (fun w ↦ e (w i)) (wordsLaw p n) := by
    apply Integrable.comp_measurable _ (measurable_pi_apply i)
    rwa [coordinate]
  refine ⟨integrable_finset_sum _ (fun i _ ↦ hh i),?_⟩
  rw [integral_finset_sum _ (fun i _ ↦ hh i)]
  have h₁ (i : Fin n) : (∫ w, e (w i) ∂wordsLaw p n) = ∫ a, e a ∂p := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable he.aestronglyMeasurable,coordinate]
  simp_rw [h₁,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end WordLaw

section Coupling

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A : Type*} [MeasurableSpace A] {n : ℕ} {p : Measure A} [IsProbabilityMeasure p]

variable {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y}

def coupling (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) (n : ℕ) :=
  (iid p).map fun w ↦ (takeWord n w,v w)

theorem couple_fst (p : Measure A) [IsProbabilityMeasure p] (hv : Measurable v) (n : ℕ) :
    (coupling p v n).map Prod.fst = wordsLaw p n :=
  Measure.fst_map_prodMk hv

theorem couple_snd (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) (n : ℕ) :
    (coupling p v n).map Prod.snd = (iid p).map v :=
  Measure.snd_map_prodMk (measurable_takeWord n)

variable {G : Type*} [Group G] [MulAction G Y] {L : A → G}

def before (L : A → G) (z : (Fin n → A) × Y) := (position L z.1)⁻¹ • z.2

variable [MeasurableSpace G] [MeasurableInv G] [MeasurableMul₂ G] [MeasurableSMul₂ G Y]

theorem before_m (hL : Measurable L) (n : ℕ) :
    Measurable (before (Y := Y) (n := n) L) :=
  ((measurable_position hL n).comp measurable_fst).inv.smul measurable_snd

theorem couple_before (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) (n : ℕ) :
    (coupling p v n).map (before L) = (iid p).map v := by
  unfold coupling
  rw [Measure.map_map (before_m hL n) ((measurable_takeWord n).prodMk hv)]
  have ht : (iid p).map (v ∘ tailSeq n) = (iid p).map v := by
    rw [← Measure.map_map hv (measurable_tailSeq n),tail_stationary]
  rw [← ht]
  apply Measure.map_congr
  filter_upwards [equivariant_word he n] with w hw
  change (position L (takeWord n w))⁻¹ • v w = v (tailSeq n w)
  rw [hw,inv_smul_smul]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [StandardBorelSpace M] [Nonempty M]
    {m : A → M}

omit [MeasurableMul₂ G] in
theorem couple_cost (hL : Measurable L) (hv : Measurable v) (hm : Measurable m)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) (n : ℕ) :
    klDiv (coupling p v n) ((wordsLaw p n).prod ((iid p).map v)) =
      n • excess (iid p) (marks m) first v :=
  (bare_joint (measurable_marks hm) (measurable_takeWord n) hv).trans
    (word_total hL hm hv he n)

end Coupling

section Bill

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A : Type*} [MeasurableSpace A] {n : ℕ} {p : Measure A} [IsProbabilityMeasure p]

variable {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {e : A → ℝ}

def bill (e : A → ℝ) (D : ℝ) (z : (Fin n → A) × Y) :=
  D - ∑ i, e (z.1 i)

theorem bill_m {D : ℝ} (he : Measurable e) :
    Measurable (bill (n := n) (Y := Y) e D) := by
  unfold bill
  fun_prop

theorem bill_mean (hv : Measurable v) (he : Measurable e) (hi : Integrable e p)
    (D : ℝ) (n : ℕ) : Integrable (bill e D) (coupling p v n) ∧
      (∫ z, bill e D z ∂coupling p v n) = D - n * ∫ a, e a ∂p := by
  haveI : IsProbabilityMeasure (coupling p v n) := Measure.isProbabilityMeasure_map
    ((measurable_takeWord n).prodMk hv).aemeasurable
  have hh := word_sum he hi n
  rw [← couple_fst p hv n] at hh
  have hu : Integrable (fun z ↦ ∑ i, e (z.1 i)) (coupling p v n) :=
    hh.1.comp_measurable measurable_fst
  refine ⟨(integrable_const _).sub hu,?_⟩
  have he' := hh.2
  rw [integral_map measurable_fst.aemeasurable hh.1.aestronglyMeasurable] at he'
  unfold bill
  rw [integral_sub (integrable_const _) hu,integral_const,probReal_univ,one_smul,he']

end Bill

end LocalTest.Masked.Directions
end
