import Triangles.Recovery

/-! # A stationary two-sided extension is fixed by its future -/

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

section Shift

variable {A : Type u}

/-- The most recent past letter is at index zero. -/
def insert (x : (ℕ → A) × A) := prepend x.2 x.1

abbrev Shift (A : Type u) := (ℕ → A) × (ℕ → A)

def move (x : Shift A) := walk insert x

lemma future (x : Shift A) (n : ℕ) :
    (move^[n] x).2 = tailSeq n x.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    funext i
    change (move^[n] x).2 (i+1) = _
    rw [ih]
    exact congrArg x.2 (show i+1+n = i+(n+1) by omega)

lemma previous (x : Shift A) (n j : ℕ) (hj : j < n) :
    (move^[n] x).1 j = x.2 (n-1-j) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change prepend ((move^[n] x).2 0) (move^[n] x).1 j = _
    cases j with
    | zero => simp [prepend,future,tailSeq]
    | succ j =>
      rw [prepend,ih j (by omega)]
      exact congrArg x.2 (show n-1-j = n+1-1-(j+1) by omega)

end Shift

section Observation

variable {A : Type u} [MeasurableSpace A]
    {m m' : Measure (Shift A)} {p : Measure A} [IsProbabilityMeasure p]

lemma visible {U V : Set (ℕ → A)} (hu : U ∈ measurableCylinders (fun _ : ℕ ↦ A))
    (hv : MeasurableSet V) :
    ∃ n : ℕ, ∃ W : Set (ℕ → A), MeasurableSet W ∧
      move^[n] ⁻¹' (U ×ˢ V) = Prod.snd ⁻¹' W := by
  obtain ⟨s,S,hs,rfl⟩ := (mem_measurableCylinders _).mp hu
  let n := s.sup id + 1
  let read : (ℕ → A) → (s → A) := fun w j ↦ w (n-1-j.val)
  have hm : Measurable read := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  refine ⟨n, read ⁻¹' S ∩ tailSeq n ⁻¹' V, (hm hs).inter (measurable_tailSeq n hv),?_⟩
  ext x
  have he : s.restrict (move^[n] x).1 = read x.2 := by
    funext j
    exact previous x n j.val (Nat.lt_succ_of_le (Finset.le_sup (f := id) j.property))
  change (s.restrict (move^[n] x).1 ∈ S ∧ (move^[n] x).2 ∈ V) ↔ _
  rw [he,future]
  rfl

lemma cylinder_eq (hm : MeasurePreserving move m m) (hm' : MeasurePreserving move m' m')
    (hs : m.map Prod.snd = m'.map Prod.snd) {U V : Set (ℕ → A)}
    (hu : U ∈ measurableCylinders (fun _ : ℕ ↦ A)) (hv : MeasurableSet V) :
    m (U ×ˢ V) = m' (U ×ˢ V) := by
  obtain ⟨n,W,hw,he⟩ := visible hu hv
  have h := (MeasurableSet.of_mem_measurableCylinders hu).prod hv
  rw [← (hm.iterate n).measure_preimage h.nullMeasurableSet,
    ← (hm'.iterate n).measure_preimage h.nullMeasurableSet,he,
    ← Measure.map_apply measurable_snd hw,← Measure.map_apply measurable_snd hw,hs]

end Observation

section Unique

variable {A : Type u} [MeasurableSpace A]
    {m m' : Measure (Shift A)} {p : Measure A} [IsProbabilityMeasure p]

theorem unique [IsFiniteMeasure m] (hm : MeasurePreserving move m m)
    (hm' : MeasurePreserving move m' m') (hs : m.map Prod.snd = m'.map Prod.snd) :
    m = m' := by
  apply Measure.ext_prod
  intro U V hu hv
  let sectionLaw := fun a : Measure (Shift A) ↦ (a.restrict (Prod.snd ⁻¹' V)).map Prod.fst
  have he (a : Measure (Shift A)) (S : Set (ℕ → A)) (hS : MeasurableSet S) :
      sectionLaw a S = a (S ×ˢ V) := by
    unfold sectionLaw
    rw [Measure.map_apply measurable_fst hS,
      Measure.restrict_apply (measurable_fst hS)]
    rfl
  have hc (S : Set (ℕ → A)) (hS : S ∈ measurableCylinders (fun _ : ℕ ↦ A)) :
      sectionLaw m S = sectionLaw m' S := by
    rw [he _ _ (.of_mem_measurableCylinders hS),he _ _ (.of_mem_measurableCylinders hS)]
    exact cylinder_eq hm hm' hs hS hv
  have hd : sectionLaw m = sectionLaw m' :=
    ext_of_generate_finite _ generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
      hc (hc _ (univ_mem_measurableCylinders _))
  rw [← he _ _ hu,← he _ _ hu,hd]

end Unique

end Past
end
