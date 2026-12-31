import Fibres.Deletion
import Fibres.Directions
import Fibres.Graphs

/-! # One reference for all the required estimates -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Fibres
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.CutRecovery

section AllTests

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {R : Ξ × A → Ξ} {z : Ξ} {n : ℕ}

open LocalTest.Masked.Atlas LocalTest.Masked.Typical
variable [StandardBorelSpace A] [Nonempty A]
    {Y B : Type*} [MeasurableSpace B] [MeasurableSpace Y] {v : (ℕ → A) → B}
    [StandardBorelSpace Y] {f : Ξ × (ℕ → A) → Y}
    {m d : ℕ} {u : B → Block m} {F : Ξ × (ℕ → A) → Frame d}
    {δ ρ L J t : ℝ}
variable {r g : ℝ} {N : ℕ → ℕ}

variable {l : ℕ} {q : Rates l} {T : Ξ × (ℕ → A) → Block l}
    {ι : Type*} [Countable ι] {S : ι → ℕ → Set (Ξ × (ℕ → A))} {β : ℝ}

def SimpleCaps (ν : Measure Ξ) [IsProbabilityMeasure ν] (p : Measure A) [IsProbabilityMeasure p]
    (f : Ξ × (ℕ → A) → Y) (F : Ξ × (ℕ → A) → Frame d) (r J : ℝ) : Prop :=
  ∀ k h : Fin d, k.val+1 = h.val →
    Mesh.Large (ν.prod (iid p)) (fun n ↦ safe (iid p) f (simple F k h) (Mesh.depth r n)
      (mass (-J*n)))

theorem local_caps (hf : Measurable f) (hF : BorelFrame F)
    (hl : ∀ k h : Fin d, k.val+1 = h.val →
      ∀ᵐ x ∂ν.prod (iid p), Local (iid p) f (simple F k h) β x)
    (hr : 0 < r) (hJ : J < β*r) :
    SimpleCaps ν p f F r J := by
  intro k h hk
  have hc := safe_large hf (hF h k) (hl k h hk) hr (sub_pos.mpr hJ)
  rw [show β*r - J - β*r = -J by ring] at hc
  exact hc

/-- Include any countable family of additional large sets, for example
sets controlling the normalized matrices at rational tolerances. -/
theorem select_reference (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (hT : Measurable T)
    (hl : ∀ᵐ x ∂ν.prod (iid p), Mesh.Lower (iid p) (fun w ↦ T (x.1,w)) q.q x.2)
    (ht : q.c ≤ q.t) (hc : SimpleCaps ν p f F r J)
    (hS : ∀ j, Mesh.Large (ν.prod (iid p)) (S j)) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ ∀ᵐ z ∂ν,
      Projected p R T (q.t-q.c) q.q N z ∧ Filtered p R f F N z r J ∧
        ∀ j, Mesh.Large (iid p) (fun i ↦ Prod.mk z ⁻¹' S j (N i)) := by
  let V := fun kh : {a : Fin d × Fin d // a.1.val + 1 = a.2.val} ↦
    guarded p R f (simple F kh.val.1 kh.val.2) r (-J)
  have hv (kh) : Mesh.Large (ν.prod (iid p)) (V kh) :=
    (hc kh.val.1 kh.val.2 kh.property).pull (refresh hR hs)
  obtain ⟨N,hN,hu⟩ := project_all (S := Sum.elim V S) hR hs hT hl (sub_nonneg.mpr ht) (by
    rintro (kh|j)
    · exact hv kh
    · exact hS j)
  refine ⟨N,hN,?_⟩
  filter_upwards [hu] with z hz
  exact ⟨hz.1,fun k h hk ↦ hz.2 (.inl ⟨(k,h),hk⟩),fun j ↦ hz.2 (.inr j)⟩

end AllTests

section TubeEntries

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {R : Ξ × A → Ξ} {z : Ξ} {n : ℕ}

open LocalTest.Masked.Atlas LocalTest.Masked.Typical
variable [StandardBorelSpace A] [Nonempty A]
    {Y B : Type*} [MeasurableSpace B] [MeasurableSpace Y] {v : (ℕ → A) → B}
    [StandardBorelSpace Y] {f : Ξ × (ℕ → A) → Y}
    {m d : ℕ} {u : B → Block m} {F : Ξ × (ℕ → A) → Frame d}
    {δ ρ L J t : ℝ}
variable {r g : ℝ} {N : ℕ → ℕ}

variable {l : ℕ} {q : Rates l} {T : Ξ × (ℕ → A) → Block l}
    {ι : Type*} [Countable ι] {S : ι → ℕ → Set (Ξ × (ℕ → A))} {β : ℝ}

/-- Each simple entry can use a different retained set. The word
conditioning is introduced only after this application. -/
theorem tube_caps (hf : Measurable f) (hF : BorelFrame F)
    (h : ∀ k h : Fin d, k.val+1 = h.val →
      Tube ν (iid p) f (simple F k h) t β)
    (hr : t < r) (hJ : J < β) :
    SimpleCaps ν p f F r J :=
  fun k j hk ↦ (h k j hk).centres hf (hF j k) hr hJ

/-- At the critical point rate, any positive interval exponent suffices.
The choice is uniform in the adjacent pair and angular tolerance. -/
theorem at_zero (hf : Measurable f) (hF : BorelFrame F)
    (h : ∀ k h : Fin d, k.val+1 = h.val →
      Tube ν (iid p) f (simple F k h) t β)
    (hr : t < r) (hb : 0 < β) :
    SimpleCaps ν p f F r (β/2) ∧ 0 < β/4 ∧ (0:ℝ) < β/2-β/4 :=
  ⟨tube_caps hf hF h hr (half_lt_self hb),by positivity,by linarith⟩

end TubeEntries

end Fibres
end
