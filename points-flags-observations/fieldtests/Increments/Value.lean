import Increments.Information

/-! # The observed information at every initial projection -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Increments
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past
open Likelihood

section Prefix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {d k : ℕ} {v : Ω → Ξ} {Z : Ω → Block d} {a : Ω → A}

def seen (v : Ω → Ξ) (Z : Ω → Block d) (h : k ≤ d) (x : Ω) :=
  (v x,start h (Z x))

def gain (μ : Measure Ω) (v : Ω → Ξ) (a : Ω → A) (Z : Ω → Block d) (h : k ≤ d) :=
  Probe.info μ a (seen v Z h)

omit [StandardBorelSpace Ξ] [Nonempty Ξ] in
lemma prefix_m (hv : Measurable v) (hz : Measurable Z) (h : k ≤ d) :
    Measurable (seen v Z h) := hv.prodMk (start_m h hz)

omit [Nonempty A] in
lemma snoc (hv : Measurable v) (ha : Measurable a) (hz : Measurable Z) (i : Fin d) :
    gain μ v a Z i.isLt =
      Probe.info μ a (fun x ↦ (seen v Z i.isLt.le x,Z x i)) := by
  have hm := prefix_m hv hz i.isLt
  have hn := (prefix_m hv hz i.isLt.le).prodMk ((measurable_pi_apply i).comp hz)
  apply le_antisymm
  · refine less hm ha hn (p := fun z ↦ (z.1.1,next z.1.2 z.2)) ?_ ?_
    · exact measurable_fst.fst.prodMk (measurable_next measurable_fst.snd measurable_snd)
    exact ae_of_all _ fun x ↦ Prod.ext rfl (all_coordinates i (Z x))
  refine less hn ha hm (p := fun z ↦ ((z.1,start (Nat.le_succ i.val) z.2),z.2 (Fin.last i.val))) ?_ ?_
  · exact (measurable_fst.prodMk (start_m _ measurable_snd)).prodMk
      ((measurable_pi_apply _).comp measurable_snd)
  exact ae_of_all _ fun _ ↦ rfl

theorem increment (hv : Measurable v) (ha : Measurable a) (hz : Measurable Z) (i : Fin d) :
    gain μ v a Z i.isLt =
      gain μ v a Z i.isLt.le +
        Wagers.channel μ (seen v Z i.isLt.le) (fun x ↦ Z x i) a
          (posterior μ (seen v Z i.isLt.le) a) := by
  rw [snoc hv ha hz]
  exact split (prefix_m hv hz i.isLt.le) ha ((measurable_pi_apply i).comp hz)

omit [Nonempty A] in
theorem monotone (hv : Measurable v) (ha : Measurable a) (hz : Measurable Z)
    {j : ℕ} (h : j ≤ d) (h' : k ≤ d) (he : j ≤ k) :
    gain μ v a Z h ≤ gain μ v a Z h' := by
  refine less (prefix_m hv hz h) ha (prefix_m hv hz h')
    (p := fun z ↦ (z.1,start he z.2)) (measurable_fst.prodMk (start_m _ measurable_snd)) ?_
  exact ae_of_all _ fun _ ↦ rfl

omit [Nonempty A] in
theorem no_gain (hv : Measurable v) (ha : Measurable a) (hz : Measurable Z)
    (h : μ.map (fun x ↦ (v x,a x)) = (μ.map v).prod (μ.map a)) :
    gain μ v a Z (Nat.zero_le d) = 0 := by
  have he : Probe.info μ a v = 0 := by
    rw [Nested.flip ha hv,Probe.info,h,klDiv_self]
  refine le_antisymm ?_ (zero_le _)
  rw [← he]
  refine less (prefix_m hv hz (Nat.zero_le d)) ha hv
    (p := fun z ↦ (z,(0 : Block 0))) (measurable_id.prodMk measurable_const) ?_
  exact ae_of_all _ fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)

end Prefix

section Value

open Past
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ξ : (ℕ → A) → Ξ}
    {d k l : ℕ} {f : Ξ × Y → Block d} {X : Ξ × (ℕ → A) → Frame d}
    {R P : Ξ × A → Ξ} {H : Form d (Ξ × A)} {e : Block d} {q : Rates k} {s t g : ℝ}
    {i : Fin d}

def value (ν : Measure Ξ) (p : Measure A) [IsProbabilityMeasure p]
    (f : Ξ × Y → Block d) (v : (ℕ → A) → Y) (n : ℕ) :=
  gain (ν.prod (iid p)) Prod.fst letter (point f v) (min_le_right n d)

omit [Nonempty A] [StandardBorelSpace A] [MeasurableSpace Y]
  [Nonempty Y] [StandardBorelSpace Y] [StandardBorelSpace Ξ] [Nonempty Ξ] in
lemma value_at (ν : Measure Ξ) (p : Measure A) [IsProbabilityMeasure p]
    (f : Ξ × Y → Block d) (v : (ℕ → A) → Y) (h : k ≤ d) :
    value ν p f v k =
      Probe.info (ν.prod (iid p)) letter (fun x ↦ (x.1,head h f v x)) := by
  unfold value
  have he : ∀ m : ℕ, ∀ h' : m ≤ d, m = k →
      gain (ν.prod (iid p)) Prod.fst letter (point f v) h' =
        Probe.info (ν.prod (iid p)) letter (fun x ↦ (x.1,head h f v x)) := by
    rintro m h' rfl
    rfl
  exact he _ _ (min_eq_left h)

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem advance
    (hf : Measurable f) (hv : Measurable v)
    (a : Code p ν ξ R) (hInv : Measurable P)
    (hinv : ∀ᵐ y ∂ν.prod p, P (R y,y.2) = y.1)
    (hstep : ∀ᵐ x ∂ν.prod (iid p), StepAt H R X (point f v) x)
    (hint : ∀ i, Integrable (cost H i) (ν.prod (iid p)))
    (hmean : ∀ i, (∫ x, cost H i x ∂ν.prod (iid p)) = -e i)
    (hp : ∀ i, 0 < e i) (i : Fin d) :
    value ν p f v (i.val+1) ≤ value ν p f v i.val + ENNReal.ofReal (e i) := by
  have hz : Measurable (point f v) := hf.comp (measurable_fst.prodMk (hv.comp measurable_snd))
  rw [value_at _ _ _ _ i.isLt,value_at _ _ _ _ i.isLt.le]
  change gain (ν.prod (iid p)) Prod.fst letter (point f v) i.isLt ≤ _
  rw [increment measurable_fst measurable_letter hz i]
  exact add_le_add le_rfl (expense hf hv a hInv hinv hstep hint hmean hp i)

omit [StandardBorelSpace Y] [Nonempty Y] [Nonempty A] in
theorem base (ν : Measure Ξ) [IsProbabilityMeasure ν] (p : Measure A) [IsProbabilityMeasure p]
    (hf : Measurable f) (hv : Measurable v) : value ν p f v 0 = 0 := by
  rw [value_at _ _ _ _ (Nat.zero_le d)]
  exact no_gain measurable_fst measurable_letter
    (Z := point f v) (hf.comp (measurable_fst.prodMk (hv.comp measurable_snd)))
    (Nested.independent_letter ν p)

omit [StandardBorelSpace Y] [Nonempty Y] [Nonempty A] in
theorem ordered_heads (ν : Measure Ξ) [IsProbabilityMeasure ν] (p : Measure A) [IsProbabilityMeasure p]
    (hf : Measurable f) (hv : Measurable v) : Monotone (value ν p f v) := by
  intro j k hjk
  exact monotone measurable_fst measurable_letter (Z := point f v)
    (hf.comp (measurable_fst.prodMk (hv.comp measurable_snd)))
    (min_le_right j d) (min_le_right k d) (min_le_min hjk le_rfl)

end Value

end Increments
end
