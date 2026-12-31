import Mesh.Stationary
import Mesh.Cutoff

/-! # The affine column at any depth and at a critical index -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Mesh
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut

section ColumnRate

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {d : ℕ}

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {m₀ : A → M}

open LocalTest.Masked.FirstCut
variable {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
open Module Likelihood
variable [MeasurableMul₂ G] [PseudoMetricSpace Y]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableSpace (E →L[ℝ] Block d)] [BorelSpace (E →L[ℝ] Block d)]
    {B : G → E →L[ℝ] E} {F : Y → E} {J : Ξ → E →L[ℝ] Block d}
    {c : Block (finrank ℝ E)} {f : Ξ × Y → Block d} {D t : ℝ}
    {o : Ξ → Block d} {z : G → E}

def reading (ν : Measure Ξ) [IsProbabilityMeasure ν] (p : Measure A) [IsProbabilityMeasure p]
    (v : (ℕ → A) → Y) (f : Ξ × Y → Block d) (t : ℝ) (n : ℕ) :=
  remaining ν (iid p) v (takeWord n) (report f t n)

def cutReading (ν : Measure Ξ) [IsProbabilityMeasure ν] (p : Measure A) [IsProbabilityMeasure p]
    (v : (ℕ → A) → Y) (f : Ξ × Y → Block d) (t : ℝ) (K : ℕ → Set (Ξ × Y)) :=
  truncated ν (iid p) v takeWord f t K

omit [MeasurableInv G] [MeasurableSMul₂ G Y] [Nonempty A] [StandardBorelSpace A]
    [Nonempty Y] [StandardBorelSpace Y] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [PseudoMetricSpace Y] in
theorem affine_patches (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hB : Measurable B) (hF : Measurable F)
    (ha : ∀ P y, F (P • y) = z P + B P (F y))
    (hJ : Measurable J)
    (hchart : ∀ a y, f (a,y) = o a + J a (F y))
    (h : ∀ᵐ w ∂iid p, ∀ i, Tendsto (fun n ↦
      log (axisLength (B (position L (takeWord n w))) i) / n) atTop (𝓝 (-c i)))
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (t : ℝ) :
    Mesh.Patches ν (iid p) v f takeWord c t := by
  let op := fun (n : ℕ) (a : Fin n → A) ↦ B (position L a)
  have hmop (n : ℕ) : Measurable (op n ∘ takeWord n) :=
    (hB.comp (measurable_position hL n)).comp (measurable_takeWord n)
  have haxes : Speeds (iid p) takeWord op c := speeds_of_logs h
  let shift := fun (n : ℕ) (a : Ξ) (x : Fin n → A) ↦ o a + J a (z (position L x))
  have hT (n : ℕ) : MeasurePreserving (tailSeq n) (iid p) (iid p) :=
    ⟨measurable_tailSeq n,tail_stationary p n⟩
  apply word_patches (o := shift) hmop hJ (hF.comp hv) hT haxes
  intro n
  have hw : ∀ᵐ w ∂(ν.prod (iid p)).map Prod.snd,
      v w = position L (takeWord n w) • v (tailSeq n w) := by
    rw [Measure.map_snd_prod,measure_univ,one_smul]
    exact equivariant_word he n
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hw] with x hx
  rw [hchart,hx,ha,map_add,← add_assoc]
  rfl

/-- Relative information for a genuine iid prefix in a rotating grid.
The axes can be arbitrary measurable linear coordinate systems. -/
theorem column_rate (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal s) (hs : 0 ≤ s)
    (hB : Measurable B) (hF : Measurable F)
    (ha : ∀ P y, F (P • y) = z P + B P (F y))
    (hJ : Measurable J) (hf : Measurable f)
    (hchart : ∀ a y, f (a,y) = o a + J a (F y))
    (hz : ∀ᵐ a ∂ν, ControlsDistance f a) (hl : ∀ᵐ w ∂iid p, Lower (iid p) v D w)
    (h : ∀ᵐ w ∂iid p, ∀ i, Tendsto (fun n ↦
      log (axisLength (B (position L (takeWord n w))) i) / n) atTop (𝓝 (-c i)))
    (ht : 0 < t) :
    AtMost (reading ν p v f t) (s - available D t c) ∧
      ∀ K : ℕ → Set (Ξ × Y), (∀ n, MeasurableSet (K n)) →
        (∀ᵐ x ∂ν.prod (iid p), ∀ᶠ n in atTop, (x.1,v x.2) ∈ K n) →
        AtMost (cutReading ν p v f t K) (s - available D t c) := by
  have hc := affine_patches hL hv he hB hF ha hJ hchart h ν t
  have hcost (n : ℕ) : klDiv ((iid p).map fun x ↦ (v x,takeWord n x))
      (((iid p).map v).prod ((iid p).map (takeWord n))) = n • ENNReal.ofReal s := by
    have h' := full_cost hL hv he hm n
    rw [hi] at h'
    exact h'
  exact ⟨hc.rate hf hv measurable_takeWord hz hl ht hs hcost,
    fun _ hk he ↦ hc.truncated_rate hf hv measurable_takeWord hz hl ht hs hcost hk he⟩

end ColumnRate

section ColumnCut

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {d : ℕ}

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [Nonempty A] [StandardBorelSpace A] [Nonempty Y] [StandardBorelSpace Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {m₀ : A → M}

open LocalTest.Masked.FirstCut
variable {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
open Module Likelihood
variable [MeasurableMul₂ G] [PseudoMetricSpace Y]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableSpace (E →L[ℝ] Block d)] [BorelSpace (E →L[ℝ] Block d)]
    {B : G → E →L[ℝ] E} {F : Y → E} {J : Ξ → E →L[ℝ] Block d}
    {c : Block (finrank ℝ E)} {f : Ξ × Y → Block d} {D t : ℝ}
    {o : Ξ → Block d} {z : G → E}

def window (f : Ξ × Y → Block d) (R : ℕ → ℝ) (n : ℕ) :=
  {z | ‖f z‖ ≤ R n}

/-- At the critical depth no positive rate is lost to the finite grid.
The radius can grow arbitrarily slowly, and the cut may be the final one. -/
theorem column (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hm : Measurable m₀)
    (hi : excess (iid p) (marks m₀) first v = ENNReal.ofReal s) (hs : 0 ≤ s)
    (hB : Measurable B) (hF : Measurable F)
    (ha : ∀ P y, F (P • y) = z P + B P (F y))
    (hJ : Measurable J) (hf : Measurable f)
    (hchart : ∀ a y, f (a,y) = o a + J a (F y))
    (hz : ∀ᵐ a ∂ν, ControlsDistance f a) (hl : ∀ᵐ w ∂iid p, Lower (iid p) v D w)
    (h : ∀ᵐ w ∂iid p, ∀ i, Tendsto (fun n ↦
      log (axisLength (B (position L (takeWord n w))) i) / n) atTop (𝓝 (-c i)))
    (hc : Monotone c) (i : Fin (finrank ℝ E)) (ht : 0 < c i)
    (heq : s ≤ (∑ j ∈ Finset.Iio i, c j) + (D-i.val)*c i)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    s = (∑ j ∈ Finset.Iio i, c j) + (D-i.val)*c i ∧
    Tendsto (fun n ↦ (reading ν p v f (c i) n).toReal / n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (cutReading ν p v f (c i) (window f R) n).toReal / n) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂⟩ := column_rate hL hv he hm hi hs hB hF ha hJ hf hchart hz hl h ht
  have h₃ := at_index hc i h₁
  refine ⟨le_antisymm heq h₃.1,h₃.2 heq,?_⟩
  apply (at_index hc i (h₂ (window f R) (fun n ↦ measurableSet_le hf.norm measurable_const)
    (ae_of_all _ fun x ↦ hR.eventually (eventually_ge_atTop ‖f (x.1,v x.2)‖)))).2 heq

end ColumnCut

end Mesh
end
