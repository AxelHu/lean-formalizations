import ReverseInformation
import Forecasts
import ConditionalAtoms

/-! ### SingularReading -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

open FlagRecovery.Polygon

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem entropy_zero_iff (hv : Measurable v) (hg : Measurable g) :
    entropy μ v g = 0 ↔ ∃ d : Y → Z, Measurable d ∧ ∀ᵐ x ∂μ, d (v x) = g x := by
  rw [entropy,excess,klDiv_eq_zero_iff]
  constructor
  · intro h
    let ρ := μ.map fun x ↦ (v x,g x)
    have e : ρ.map (fun z ↦ (z,z.2)) =
        ρ ⊗ₘ (posterior μ v g).comap Prod.fst measurable_fst := by
      unfold ρ
      rw [Measure.map_map (show Measurable (fun z : Y × Z ↦ (z,z.2)) by fun_prop) (hv.prodMk hg)]
      exact h
    obtain ⟨d,hd,he⟩ := read_graph measurable_snd measurable_fst (posterior μ v g) e
    exact ⟨d,hd,ae_of_ae_map (hv.prodMk hg).aemeasurable he⟩
  rintro ⟨d,hd,he⟩
  exact sufficient_of_reading hv hg hg hd he

variable {L : Motion Y A Z}

/-- The asymptotic rate is the full initial information exactly
when the target can be updated in reverse. -/
theorem inverse_iff (R : Realizes L μ v a g T)
    {G : Y × (ℕ → A) → Z} (hG : Measurable G)
    (h : ∀ᵐ x ∂μ, G (v x,tape T a x) = g x)
    (hf : excess μ v a g ≠ ∞) :
    (⨅ m, gain μ v a T g m) = excess μ v a g ↔
      ∃ d : (Y × A) × Z → Z, Measurable d ∧
        ∀ᵐ x ∂μ, d ((v x,a x),g x) = (g ∘ T) x := by
  have e := inverse_one R hG h hf
  rw [← entropy_zero_iff ((R.visible.prodMk R.letter).prodMk R.target) (R.target.comp R.shift)]
  constructor
  · intro b
    rw [b] at e
    exact (ENNReal.add_right_inj hf).mp (e.symm.trans (add_zero _).symm)
  intro b
  rw [b,add_zero] at e
  exact e.symm

/-- With the record, input prefix and output supplied, the realized
future target is a positive atom of its own conditional law. -/
theorem inverse_atomic (R : Realizes L μ v a g T)
    {G : Y × (ℕ → A) → Z} (hG : Measurable G)
    (h : ∀ᵐ x ∂μ, G (v x,tape T a x) = g x)
    (hf : excess μ v a g ≠ ∞) (n : ℕ) :
    atomic μ (fun x ↦ ((v x,takeWord n (tape T a x)),g x)) (g ∘ T^[n]) := by
  let D := visible_record R
  have hd := decreasing D R.target L.move_meas R.carry
  have h₀ : gain μ v a T g 0 ≠ ∞ := by rwa [gain_zero D R.target]
  have fin : amount μ v a T g n ≠ ∞ := by
    rw [gains D R.target]
    exact ENNReal.sum_ne_top.mpr fun j _ ↦ ne_top_of_le_ne_top h₀ (hd (Nat.zero_le j))
  apply atom_of_entropy ((R.visible.prodMk
    ((measurable_takeWord n).comp (measurable_tape R.shift R.letter))).prodMk R.target)
    (R.target.comp (R.shift.iterate n))
  rw [inverse_balance R hG h hf n] at fin
  exact (ENNReal.add_ne_top.mp fin).2

end FlagRecovery.Increments

/-! ### SingularFibres -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

open FlagRecovery.Polygon

omit [StandardBorelSpace Y] [Nonempty Y] in
lemma atomic_fibres (hv : Measurable v) (hg : Measurable g) (ha : atomic μ v g) :
    ∀ᵐ y ∂μ.map v, ∃ s : Set Z, s.Countable ∧ ∀ᵐ z ∂posterior μ v g y, z ∈ s := by
  let K := posterior μ v g
  let E := {t : Y × Z | 0 < K t.1 {t.2}}
  have m : MeasurableSet E := by
    let H : Kernel (Y × Z) Z := K.comap (Prod.fst : Y × Z → Y) measurable_fst
    have u : Measurable (fun t ↦ H t (Prod.mk t ⁻¹' {w : (Y × Z) × Z | w.2 = w.1.2})) :=
      Kernel.measurable_kernel_prodMk_left (measurable_relation measurable_snd measurable_fst.snd)
    exact measurableSet_lt measurable_const u
  have h : ∀ᵐ t ∂μ.map v ⊗ₘ K, t ∈ E := by
    rw [← show (μ.map fun x ↦ (v x,g x)) = μ.map v ⊗ₘ K from joint_posterior hg]
    exact (ae_map_iff (hv.prodMk hg).aemeasurable m).mpr ha
  filter_upwards [(Measure.ae_compProd_iff m).mp h] with y hy
  refine ⟨{z | 0 < K y {z}},?_,hy⟩
  exact Measure.countable_meas_level_set_pos (μ := K y) (show Measurable (id : Z → Z) from measurable_id)

variable {L : Motion Y A Z}

/-- The inverse-fibre conclusion concerns almost every conditioning
value and requires no countability of the original alphabet. -/
theorem inverse_fibres (R : Realizes L μ v a g T)
    {G : Y × (ℕ → A) → Z} (hG : Measurable G)
    (h : ∀ᵐ x ∂μ, G (v x,tape T a x) = g x)
    (hf : excess μ v a g ≠ ∞) (n : ℕ) :
    let c := fun x ↦ ((v x,takeWord n (tape T a x)),g x)
    ∀ᵐ y ∂μ.map c, ∃ s : Set Z, s.Countable ∧ ∀ᵐ z ∂posterior μ c (g ∘ T^[n]) y, z ∈ s :=
  atomic_fibres ((R.visible.prodMk
    ((measurable_takeWord n).comp (measurable_tape R.shift R.letter))).prodMk R.target)
    (R.target.comp (R.shift.iterate n)) (inverse_atomic R hG h hf n)

end FlagRecovery.Increments
