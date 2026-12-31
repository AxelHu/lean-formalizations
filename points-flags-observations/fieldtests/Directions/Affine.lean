import Directions.Coupling
import Directions.Savings
import Directions.Selection

/-! # From a first-letter gap to narrow lists at all grid depths -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Directions
open LocalTest.Masked.FirstCut

section Uniform

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A M : Type*} [MeasurableSpace A] [Nonempty A] [StandardBorelSpace A]
    [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M}
    {d : ℕ} {v : (ℕ → A) → Block d}
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] [MeasurableMul₂ G]
    [MulAction G (Block d)] [MeasurableSMul₂ G (Block d)] {L : A → G}
    {α s : ℝ} {e J k : A → ℝ}

/-- A uniform bound at every physical scale. Only the *ratio* N of
the two meshes has to dominate the controlled exponential expansion.
No finite entropy of the point at the outer mesh is required. -/
theorem affine_increment (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hm' : Measurable e) (he' : Integrable e p)
    (h : ∀ᵐ a ∂p, Gain d (L a) α (e a))
    {n N : ℕ} (hn : 0 < N) (hα : n*α ≤ log N) {r : ℝ} (hr : 0 < r) :
    increment ((iid p).map v) (index (r*N)) (index r) ≤
      ENNReal.ofReal (d * (log 3 + log N) - n * ((∫ a, e a ∂p) - s)) := by
  let μ := (iid p).map v
  let ν := wordsLaw p n
  let P := coupling p v n
  let D := (d:ℝ) * (log 3 + log N)
  let c := index (d := d) (r*N)
  let t := c ∘ (before (n := n) L)
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hv.aemeasurable
  haveI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map
    ((measurable_takeWord n).prodMk hv).aemeasurable
  have ha : P.map t = μ.map c := by
    rw [← Measure.map_map (index_m _) (before_m hL n),couple_before hL hv he]
  have hk : klDiv P (ν.prod μ) = n * ENNReal.ofReal s := by
    rw [couple_cost hL hv hm he n,hi,nsmul_eq_mul]
  have hfin : klDiv P (ν.prod μ) ≠ ∞ := by rw [hk]; finiteness
  obtain ⟨hI,hE⟩ := bill_mean hv hm' he' D n
  have hl : ∀ᵐ w ∂ν, ∀ z : Address d, codeSum μ (pair c (index r))
      (fun y ↦ bill e D (w,y)) {y | t (w,y) = z} ≤ 1 := by
    filter_upwards [word_property h n] with w hw
    exact fun z ↦ (Gain.word L e hw).afford hn hα hr μ z
  have hx := increment_bound (index_m _) (index_m _) ((index_m _).comp (before_m hL n))
    (couple_snd p v n) ha hfin (bill_m hm') hI hl
  apply hx.trans
  apply le_of_eq
  rw [hk,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hs,hE]
  congr 1
  unfold D
  ring

end Uniform

section Deficit

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A M : Type*} [MeasurableSpace A] [Nonempty A] [StandardBorelSpace A]
    [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M}
    {d : ℕ} {v : (ℕ → A) → Block d}
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] [MeasurableMul₂ G]
    [MulAction G (Block d)] [MeasurableSMul₂ G (Block d)] {L : A → G}
    {α s : ℝ} {e J k : A → ℝ}

variable [NeZero d]

/-- A conditional entropy gap at every spatial scale and every
sufficiently large integer refinement. -/
def Deficit (μ : Measure (Block d)) (θ : ℝ) (N : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → increment μ (index (r*N)) (index r) ≤
    ENNReal.ofReal (d*(1-3*θ)*log N)

theorem deficit_of_gain (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hα : 0 < α) (hm' : Measurable e) (he' : Integrable e p)
    (h : ∀ᵐ a ∂p, Gain d (L a) α (e a))
    (hgap : s < ∫ a, e a ∂p) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧
      ∀ᶠ N : ℕ in atTop, Deficit ((iid p).map v) θ N := by
  have hγ := sub_pos.mpr hgap
  refine ⟨_,slack_pos d hα hγ,min_le_left _ _,?_⟩
  filter_upwards [schedule d hα hγ] with N hN
  obtain ⟨hN,n,hn,hc⟩ := hN
  intro r hr
  exact (affine_increment hL hm hv he hs hi hm' he' h (by omega : 0 < N) hn hr).trans
    (ENNReal.ofReal_le_ofReal hc)

/-- From the ordinary first-letter information, the mean log
Jacobian and one integrable log norm. No coordinate entropy or
separate Lyapunov limit is used anywhere in this implication. -/
theorem deficit_of_moments (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hJ : Measurable J) (hk : Measurable k)
    (hJ' : Integrable J p) (hk' : Integrable k p)
    (h : ∀ᵐ a ∂p, Backward d (L a) (J a) (k a))
    (hgap : s < ∫ a, J a ∂p) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧
      ∀ᶠ N : ℕ in atTop, Deficit ((iid p).map v) θ N := by
  obtain ⟨α,e,hα,hm',he',hr,h₁⟩ := one_letter hJ hk hJ' hk' h hgap
  exact deficit_of_gain hL hm hv he hs hi hα hm' he' h₁ hr

end Deficit

section Chosen

variable {d : ℕ} [NeZero d] {μ : Measure (Block d)} [IsProbabilityMeasure μ]
    {θ R M β : ℝ} {N : ℕ} {J : Type*} [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J] {σ : Measure J} [IsProbabilityMeasure σ]
    {v : J → Block d}

theorem Deficit.lists (h : Deficit μ θ N) (ht : 0 < θ) (hu : θ ≤ 1/4) (hn : 1 < N)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (B : Fin d → Set J) (hσ : ∀ i, ENNReal.ofReal β ≤ σ (B i))
    (hd : ∀ e : Fin d → J, (∀ i, e i ∈ B i) → Dual (v ∘ e) M)
    {r : ℝ} (hr : 0 < r) :
    ∃ g : Address d → J → Finset (Address d),
      (∀ z j, Narrow (middle 1) (v j) R (budget d (width θ N) M R) (M*R+1) (g z j)) ∧
      MeasurableSet (capture (atom (index (r*N)) (index r)) g) ∧
      β * θ ≤ d * (σ.prod μ).real (capture (atom (index (r*N)) (index r)) g) := by
  obtain ⟨hp,he,hg⟩ := widths (d := d) ht hu hn
  exact strict_lists (index_m _) (index_m _) hp (by linarith : θ ≤ 1)
    ((h _ hr).trans (ENNReal.ofReal_le_ofReal hg)) (exp_pos _).le he hR hM hβ
    (fun _ ↦ B) (fun _ ↦ hσ) (v := fun _ ↦ v) (fun _ ↦ hd) (fun _ ↦ middle 1)

end Chosen

end LocalTest.Masked.Directions
end
