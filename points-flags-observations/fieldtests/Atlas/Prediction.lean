import Atlas.Resampling
import Atlas.Annuli

/-! # Deterministic forecasts at every resolution -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Atlas

section Bridge

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A Y : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y} {δ α : ℝ}
variable {G I : Type*} [Group G] [MulAction G Y] [Fintype I] [DecidableEq I]
    {g : G → Basis I} {L : A → G} {c η : ℝ} {f : G → Y}
/-- Test an arbitrary single matrix, with no random product in sight.
The readout need not be measurable on the ambient group. -/
def Detects (g : G → Basis I) (μ : Measure Y) (δ η c : ℝ) (f : G → Y) : Prop :=
  ∀ P Q : G, Fits 2 (g P) (g Q) → ∀ y, δ ≤ dist (f Q) y →
    c ≤ μ.real {x | η ≤ dist (P • x) y}

def Transfer (g : G → Basis I) (μ : Measure Y) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (η c : ℝ) (f : G → Y), 0 < η ∧ 0 < c ∧ Detects g μ δ η c f

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSMul₂ G Y]

omit [StandardBorelSpace A] in
theorem Detects.err (h : Detects g ((iid p).map v) δ η c f)
    (hv : Measurable v) (hL : Measurable L) (hc : 0 < c)
    {i j : ℕ} {z : (ℕ → A) → Y} (hz : Measurable z)
    (he : ∀ᵐ w ∂iid p, ∃ Q, z w = f Q ∧
      Fits 2 (g (position L (takeWord j (tailSeq i w)))) (g Q)) :
    c * Probe.miss p v δ i z ≤ ((iid p).prod (iid p)).real
      {t | η ≤ dist (position L (takeWord j t.1) • v t.2) (v t.1)} := by
  let E : Set ((ℕ → A) × (ℕ → A)) :=
    {t | η ≤ dist (position L (takeWord j t.1) • v t.2) (v t.1)}
  have hP : Measurable (fun t : (ℕ → A) × (ℕ → A) => position L (takeWord j t.1)) :=
    (measurable_position hL j).comp ((measurable_takeWord j).comp
    measurable_fst)
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const ((hP.smul (hv.comp measurable_snd)).dist
      (hv.comp measurable_fst))
  have hs := (shift_law p i).prod (MeasurePreserving.id (iid p))
  rw [← hs.measureReal_preimage hE.nullMeasurableSet]
  refine sections (measurableSet_le measurable_const
    (hz.dist (hv.comp (measurable_tailSeq i)))) (hs.measurable hE) hc.le ?_
  filter_upwards [he] with w hw
  obtain ⟨Q,hz',hQ⟩ := hw
  intro hmiss
  change δ ≤ dist (z w) (v (tailSeq i w)) at hmiss
  rw [hz'] at hmiss
  have hb := h _ _ hQ _ hmiss
  have hm : MeasurableSet {x : Y | η ≤ dist (position L (takeWord j (tailSeq i w)) • x)
      (v (tailSeq i w))} :=
    measurableSet_le measurable_const ((measurable_const.smul measurable_id).dist measurable_const)
  unfold Measure.real at hb
  rw [Measure.map_apply hv hm] at hb
  exact hb

end Bridge

section Rules

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A Y : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y} {δ α : ℝ}
variable {G I : Type*} [Group G] [MulAction G Y] [Fintype I] [DecidableEq I]
    {g : G → Basis I} {L : A → G} {c η : ℝ} {f : G → Y}
variable {T : Set A} {a : ℝ} {n : ℕ} [Nonempty Y]
omit [MetricSpace Y] [SecondCountableTopology Y] [BorelSpace Y] [MulAction G Y] in
/-- A countable alphabet on a standard Borel ambient space suffices.
Only a countable set of values of the reader is ever used. -/
theorem Survey.rule (r : Survey (g ∘ position L) (words T n) a)
    (hg : Lifts g) (ha : 1 ≤ a) (hT : T.Countable) (ht : ∀ᵐ x ∂p, x ∈ T)
    (f : G → Y) (i : ℕ) :
    ∃ F : (Fin i → A) × ℕ → Y, Measurable F ∧
      ∀ j : ℕ, n = i + j → ∀ᵐ w ∂iid p, ∃ Q,
        Probe.guess (r.report ∘ takeWord n) i F w = f Q ∧
        Fits 2 (g (position L (takeWord j (tailSeq i w)))) (g Q) := by
  let q (z : (Fin i → A) × ℕ) := (position L z.1)⁻¹ * position L (r.centre z.2)
  obtain ⟨F,hF,hF'⟩ := extend_on ((words_countable hT i).prod
    (Set.countable_univ (α := ℕ))) (f ∘ q)
  refine ⟨F,hF,?_⟩
  intro j he
  filter_upwards [words_ae ht i,words_ae ht n] with w hwi hwn
  let z := (takeWord i w, r.report (takeWord n w))
  refine ⟨q z,hF' (show z ∈ words T i ×ˢ univ from ⟨hwi,mem_univ _⟩),?_⟩
  have hn := r.near (takeWord n w) hwn
  have hb : Fits 2 (g (position L (takeWord n w))) (g (position L (r.centre z.2))) :=
    ⟨near_bound hn.2 (radius_mem ha).2,near_bound hn.1 (radius_mem ha).2⟩
  have hs := hg.translate ((position L (takeWord i w))⁻¹) hb
  have he' : (position L (takeWord i w))⁻¹ * position L (takeWord n w) =
      position L (takeWord j (tailSeq i w)) := by
    subst n
    rw [shift_take,inv_mul_cancel_left]
  rw [he'] at hs
  exact hs

end Rules

section Mean

theorem late_cost (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ → ℝ, (∀ i, t i ≤ 1) →
      (∀ i j, n = i+j → J ≤ j → t i ≤ δ/2) →
      ∑ i ∈ Finset.range n, t i ≤ n * δ := by
  filter_upwards [eventually_ge_atTop J,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (J / (δ/2)))] with n hn hJ
  intro t h₁ h₂
  have he : n-J+J = n := Nat.sub_add_cancel hn
  have hs : ∑ i ∈ Finset.range (n-J), t i ≤ (n-J : ℕ) * (δ/2:ℝ) := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => δ/2) ?_) ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      exact h₂ i (n-i) (by omega) (by omega)
    · simp
  have ht : ∑ i ∈ Finset.range J, t (n-J+i) ≤ (J:ℝ) := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => h₁ _)) ?_
    simp
  have hk := (div_le_iff₀ (half_pos hδ)).mp hJ
  have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n J)) (half_pos hδ).le
  have he' := Finset.sum_range_add t (n-J) J
  rw [he] at he'
  rw [he']
  linarith

end Mean

section Forecast

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A Y : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y} {δ α : ℝ}
variable {G I : Type*} [Group G] [MulAction G Y] [Fintype I] [DecidableEq I]
    {g : G → Basis I} {L : A → G} {c η : ℝ} {f : G → Y}
variable {T : Set A} {a : ℝ} {n : ℕ} [Nonempty Y]
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSMul₂ G Y]

/-- The same threshold works for every resolution and every maximal net.
The permissible words need only have full probability. -/
theorem Transfer.predict (h : Transfer g ((iid p).map v))
    (hg : Lifts g) (hv : Measurable v) (hL : Measurable L)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hT : T.Countable) (ht : ∀ᵐ x ∂p, x ∈ T) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 1 ≤ a →
      ∀ r : Survey (g ∘ position L) (words T n) a,
        Probe.Predicts p v (r.report ∘ takeWord n) n δ := by
  obtain ⟨η,c,f,hη,hc,hf⟩ := h δ hδ
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (test_mass p hv he hη (mul_pos hc (half_pos hδ)))
  filter_upwards [late_cost J hδ] with n hn
  intro a ha r
  choose F hF hF' using r.rule hg ha hT ht f
  refine ⟨F,hF,hn _ (fun i => measureReal_le_one) ?_⟩
  intro i j hij hj
  have hr := (r.measurable (words_countable hT n)).comp (measurable_takeWord n)
  have h₁ := hf.err hv hL hc (Probe.measurable_guess hr (hF i)) (hF' i j hij)
  exact le_of_mul_le_mul_left (h₁.trans (hJ j hj)) hc

end Forecast

end LocalTest.Masked.Atlas
end
