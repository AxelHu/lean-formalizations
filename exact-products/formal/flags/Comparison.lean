import ListTransfer
import Averaged

/-!
One comparison on a fixed fibre of side information. The cutoff can
include an auxiliary uniform variable. Only accepted records must be
represented by the retained product measure. Thus the relative entropy
on the right is computed *before* deletion.
-/

noncomputable section
namespace FlagRecovery.Energy
open Set MeasureTheory Real Filter Function
open FlagRecovery.Posterior

variable {T I J U : Type*} [Fintype J] [MeasurableSpace U]

/-- Accepted records cover entire record fibres. Each of these fibres
may meet many list cells. -/
theorem list_cover (m : Measure U) [IsFiniteMeasure m] (t : T)
    (q : T → J → ℝ) (E : J → Set T) (l : Finset I) (C : I → Set U)
    (record : U → J) (fibre : ∀ j, MeasurableSet {x | record x = j})
    (law : ∀ j, t ∈ E j → q t j ≤ m.real {x | record x = j})
    (cover : ∀ x, t ∈ E (record x) → ∃ i ∈ l, x ∈ C i) :
    accepted q E t ≤ ∑ i ∈ l, m.real (C i) := by
  let B (j : J) := {x | record x = j} ∩ { _x : U | t ∈ E j }
  have me (j : J) : MeasurableSet (B j) := by
    by_cases h : t ∈ E j
    · simpa [B, h] using fibre j
    · simp [B, h]
  have dis : Pairwise (Disjoint on B) := by
    intro i j ne
    exact Set.disjoint_left.mpr (fun x hi hj =>
      ne ((show record x = i from hi.1).symm.trans hj.1))
  have h : accepted q E t ≤ ∑ j, m.real (B j) := by
    refine Finset.sum_le_sum ?_
    intro j _
    by_cases a : t ∈ E j
    · rw [indicator_of_mem a]
      simpa [B, a] using law j a
    · rw [indicator_of_notMem a]
      exact measureReal_nonneg
  rw [← measureReal_iUnion_fintype dis me] at h
  refine h.trans ((measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le l C))
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨i,hi,hi'⟩ := cover x (by rw [show record x = j from hj.1]; exact hj.2)
  exact mem_iUnion₂.mpr ⟨i,hi,hi'⟩

variable {S Q : Type*} [MeasurableSpace S] [MeasurableSpace Q] [MeasurableSpace T]
  {μ : Measure S} {ν : Measure Q} {ρ : Measure T}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure ρ]

/-- A quantitative form of the energy and relative entropy comparison.
The parameter u is in natural units. The cell family may vary with t.
The proof does not charge entropy for the fresh random variable. -/
theorem two_scale_list {X Y : S → ℝ} {P R : T → Q → ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (hp : Measurable (uncurry P)) (hr : Measurable (uncurry R))
    {a b s e c N : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b) (sp : 0 ≤ s)
    (ep : 0 ≤ e) (cp : 0 ≤ c) (np : 0 ≤ N)
    (first : IntervalMass μ X a) (second : IntervalMass μ Y b)
    (hm : μ.real univ ≤ 1) (hn : ν.real univ ≤ 1)
    {H : Set T} (mh : MeasurableSet H)
    (escape : ∀ u ∉ lowBand s, ∀ v : Sample, ∀ y : Q, ∃ B : Set Q,
      MeasurableSet B ∧ ν.real B ≤ e ∧ ∀ x ∉ B,
        kernel (ρ.restrict H) (shiftedPhase P R u v) y x ≤ c)
    (L : T → Finset I) (C : T → I → Set (S × Q))
    (size : ∀ t, ((L t).card : ℝ) ≤ N) (cut : ∀ t ∉ H, L t = ∅)
    (grid : ∀ t ∈ H, Rectangles (fun z => X z.1 + P t z.2)
      (fun z => Y z.1 + R t z.2) (L t) (C t))
    (p q : T → J → ℝ) (E : J → Set T) (u : ℝ)
    (pos : ∀ t j, 0 ≤ p t j) (nonneg : ∀ t j, 0 ≤ q t j)
    (one : ∀ t, ∑ j, p t j = 1) (one' : ∀ t, ∑ j, q t j = 1)
    (ac : ∀ᵐ t ∂ρ, ∀ j, 0 < p t j → 0 < q t j)
    (record : S × Q → J)
    (fibre : ∀ j, MeasurableSet {z | record z = j})
    (law : ∀ t j, t ∈ E j → q t j ≤ (μ.prod ν).real {z | record z = j})
    (cover : ∀ t z, t ∈ E (record z) → ∃ i ∈ L t, z ∈ C t i)
    (int : Integrable (accepted p E) ρ) (ik : Integrable (divergence p q) ρ) :
    2 * u * (∫ t, accepted p E t ∂ρ) ≤ 2 * (∫ t, divergence p q t ∂ρ)
        + 1 + exp (2*u) * N * (192 * (2*s*b + (e+c)*a)) := by
  let m (t : T) (i : I) := (μ.prod ν).real (C t i)
  let cost := H.indicator (majorant μ ν X Y P R)
  have energy (t : T) : ∑ i ∈ L t, m t i ^ 2 ≤ cost t := by
    by_cases h : t ∈ H
    · rw [show cost t = majorant μ ν X Y P R t from indicator_of_mem h _]
      exact majorizes hx hy hp hr t (grid t h)
    · rw [show cost t = 0 from indicator_of_notMem h _, cut t h, Finset.sum_empty]
  have ok (t : T) : accepted q E t ≤ ∑ i ∈ L t, m t i :=
    list_cover (μ.prod ν) t q E (L t) (C t) record fibre (law t) (cover t)
  have ic : Integrable cost ρ := (majorant_int hx hy hp hr).indicator mh
  have hb := transfer_list p q E L m cost u N pos nonneg one one' ac
    (Eventually.of_forall size) (Eventually.of_forall energy) (Eventually.of_forall ok)
    int ik ic
  have hd : (ρ.restrict H).real univ ≤ 1 := by
    rw [measureReal_restrict_apply_univ]
    exact (measureReal_mono (subset_univ H)).trans_eq probReal_univ
  have up : (∫ t, cost t ∂ρ) ≤ 192 * (2*s*b + (e+c)*a) := by
    rw [show cost = H.indicator (majorant μ ν X Y P R) from rfl, integral_indicator mh]
    exact two_scale_energy hx hy hp hr ap bp sp ep cp first second hm hn hd escape
  exact hb.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left up (mul_nonneg (exp_pos _).le np)))

end FlagRecovery.Energy
