import RenewalProducts

/-! Passing from a countable alphabet to its image in the space of
transformations. No topology or measurable structure is needed on
the state space or on the space of all functions. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

open Report
variable {A X : Type*}

/-- An actual map, with no distinguished choice of spelling. -/
structure Merged (f : A → X → X) where
  act : X → X
  realized : ∃ a, f a = act

variable (f : A → X → X)

def embed (i : A) : Merged f := ⟨f i,i,rfl⟩

theorem Merged.distinct : Function.Injective (Merged.act (f := f)) := by
  rintro ⟨x,_⟩ ⟨y,_⟩ (h : x = y)
  cases h
  rfl

theorem embed_onto : Function.Surjective (embed f) := by
  rintro ⟨x,i,rfl⟩
  exact ⟨i,rfl⟩

instance [Countable A] : Countable (Merged f) :=
  (embed_onto f).countable

instance : MeasurableSpace (Merged f) := ⊤

instance : MeasurableSingletonClass (Merged f) :=
  ⟨fun _ => trivial⟩

theorem embed_product (w : List A) :
    branch Merged.act (w.map (embed f)) = branch f w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.map_cons,branch,branch,ih]; rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]

/-- The image law counts all spellings of a given function. -/
def mergeLaw (p : Measure A) (f : A → X → X) : Measure (Merged f) :=
  p.map (embed f)

theorem merge_preserving (p : Measure A) :
    MeasurePreserving (embed f) p (mergeLaw p f) :=
  ⟨measurable_of_countable _,rfl⟩

instance (p : Measure A) [IsProbabilityMeasure p] :
    IsProbabilityMeasure (mergeLaw p f) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

variable (p : Measure A) [IsProbabilityMeasure p]

omit [IsProbabilityMeasure p] in
theorem merged_atom (s : Merged f) :
    (mergeLaw p f).real {s} = p.real {i | f i = s.act} := by
  have pre : embed f ⁻¹' {s} = {i | f i = s.act} := Set.ext fun _ =>
    (Merged.distinct f).eq_iff.symm
  rw [Measure.real,mergeLaw,Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _),pre]
  rfl

theorem merged_positive (pos : ∀ i, 0 < p.real {i}) (s : Merged f) :
    0 < (mergeLaw p f).real {s} := by
  obtain ⟨i,hi⟩ := s.realized
  rw [merged_atom]
  exact (pos i).trans_le (measureReal_mono (singleton_subset_iff.mpr hi))

variable {p}

theorem merged_finite (cost : FiniteLetters p) :
    FiniteLetters (mergeLaw p f) := by
  let e := merge_preserving f p
  apply (transfer e (identityReport _)).mp
  exact (finer (Y := (identityReport _).pull e.measurable) cost
    (ae_of_all _ fun _ => ae_of_all _ fun _ h => congrArg (embed f) h)).1

theorem merged_position (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    positionBits (mergeLaw p f) Merged.act n = positionBits p f n := by
  rw [← observed _ _ _ (draw_map p (merge_preserving f p) n),← H_product]
  unfold H
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  let R := report Merged.act (List.map (embed f))
  have eq : R.fibre (R x) = (readProduct f).fibre (readProduct f x) := by
    ext y
    change R y = R x ↔ readProduct f y = readProduct f x
    rw [report_eq,read_eq,embed_product,embed_product]
  exact congrArg (fun s => bits ((draw p n).real s)) eq

theorem merged_rate (p : Measure A) [IsProbabilityMeasure p] :
    rateBits (mergeLaw p f) Merged.act = rateBits p f := by
  unfold rateBits
  simp only [merged_position]

end Renewal
end
