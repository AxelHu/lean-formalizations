import Past.Algebraic

/-! # Varying adjacent entries among the free coordinates -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Past
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Unseen

open Fibres
variable {A : Type u} [MeasurableSpace A] {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {p : Measure A} [IsProbabilityMeasure p] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {d l : ℕ} {X : Ξ × (ℕ → A) → Frame d} {f : Ξ × Y → Block d} {v : (ℕ → A) → Y}

abbrev Free (d l : ℕ) :=
  {r : Fin d × Fin d // r.2 < r.1} ⊕ {i : Fin d // l ≤ i.val}

def base (h : l ≤ d) (f : Ξ × Y → Block d) (v : (ℕ → A) → Y)
    (x : Ξ × (ℕ → A)) := (x.1,head h f v x)

def unseen (l : ℕ) (X : Ξ × (ℕ → A) → Frame d) (f : Ξ × Y → Block d)
    (v : (ℕ → A) → Y) (x : Ξ × (ℕ → A)) : Free d l → ℝ
  | .inl r => (X x).val r.val.1 r.val.2
  | .inr i => point f v x i.val

lemma base_meas (h : l ≤ d) (hf : Measurable f) (hv : Measurable v) :
    Measurable (base h f v) := measurable_fst.prodMk (head_m h hf hv)

lemma unseen_meas (l : ℕ) (hx : BorelFrame X) (hf : Measurable f) (hv : Measurable v) :
    Measurable (unseen l X f v) := by
  apply measurable_pi_iff.mpr
  rintro (r|i)
  · exact hx _ _
  exact (measurable_pi_apply i.val).comp (hf.comp
    (measurable_fst.prodMk (hv.comp measurable_snd)))

end Unseen

section HeadFibres

open Fibres
variable {A : Type u} [MeasurableSpace A] {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {p : Measure A} [IsProbabilityMeasure p] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {d l : ℕ} {X : Ξ × (ℕ → A) → Frame d} {f : Ξ × Y → Block d} {v : (ℕ → A) → Y}

/-- For each adjacent entry there are fibres on which it varies. -/
def Adjacent (p : Measure A) [IsProbabilityMeasure p] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (h : l ≤ d) (X : Ξ × (ℕ → A) → Frame d) (f : Ξ × Y → Block d) (v : (ℕ → A) → Y) :=
  ∀ (i j : Fin d) (hij : i.val+1 = j.val),
    Varies (ν.prod (iid p)) (base h f v) (unseen l X f v)
      (Sum.inl ⟨(j,i),show i < j from Fin.lt_def.mpr (by omega)⟩)

/-- Ordinary algebraic density of the conditional supports in the
unobserved point coordinates and the strictly lower frame entries. -/
def DenseFibres (p : Measure A) [IsProbabilityMeasure p] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (h : l ≤ d) (X : Ξ × (ℕ → A) → Frame d) (f : Ξ × Y → Block d) (v : (ℕ → A) → Y) :=
  ∀ᵐ y ∂(ν.prod (iid p)).map (base h f v),
    fibre (ν.prod (iid p)) (base h f v) (unseen l X f v) y = univ

theorem DenseFibres.adjacent {h : l ≤ d} (hf : Measurable f) (hv : Measurable v)
    (hd : DenseFibres p ν h X f v) : Adjacent p ν h X f v := by
  haveI := Measure.isProbabilityMeasure_map (μ := ν.prod (iid p)) (base_meas h hf hv).aemeasurable
  intro i j hij
  exact varies_of_full _ (Eventually.frequently hd)

theorem Adjacent.unreadable {h : l ≤ d} (hx : BorelFrame X)
    (hf : Measurable f) (hv : Measurable v) (ha : Adjacent p ν h X f v) (i j : Fin d)
    (hij : i.val+1 = j.val) :
    ¬∃ b : Ξ × Block l → ℝ, Measurable b ∧
      ∀ᵐ x ∂ν.prod (iid p), b (x.1,head h f v x) = simple X i j x :=
  Past.unreadable (w := unseen l X f v) (i := Sum.inl ⟨(j,i),show i < j from Fin.lt_def.mpr (by omega)⟩)
    (base_meas h hf hv) (unseen_meas l hx hf hv) (ha i j hij)

end HeadFibres

end Past
end
