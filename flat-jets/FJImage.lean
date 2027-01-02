import FJThrough

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ContDiff
namespace FlatJets

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {U : Set E} {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable [FiniteDimensional ℝ E] {f : E → F} {ι : Type}
  [Countable ι] [MeasurableSpace F] {ν : Measure F} {A : Set E}

/-- The defect has zero jet and is nonzero as a germ. -/
def Witness (f : E → F) (P : E →L[ℝ] E) (x : E) : Prop :=
  FlatAt (f - f ∘ through P x) x ∧ ¬ f =ᶠ[𝓝 x] f ∘ through P x

/-- The three null-image inputs concern the bad differential, local exact
    factorization, and source-null parts. No measurability of A is required. -/
theorem RegularNull.carry (h : RegularNull μ U) (hu : IsOpen U) (hA : A ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (P : ι → E →L[ℝ] E)
    (hd : ν (f '' {x ∈ A | ∀ i, residual F (P i) (fderiv ℝ f x) ≠ 0}) = 0)
    (hl : ∀ i, ν (f '' {x ∈ A | f =ᶠ[𝓝 x] f ∘ through (P i) x}) = 0)
    (hn : ∀ B ⊆ A, μ B = 0 → ν (f '' B) = 0) :
    ν (f '' A \ f '' {x ∈ A | ∃ i, Witness f (P i) x}) = 0 := by
  let B := {x | ¬ ∀ i, x ∈ U → residual F (P i) (fderiv ℝ f x) = 0 →
    FlatAt (f - f ∘ through (P i) x) x}
  have hb : μ B = 0 :=
    ae_iff.mp (ae_all_iff.mpr fun i => h.flat hu hf (P i))
  have he := hn (A ∩ B) inter_subset_left (measure_mono_null inter_subset_right hb)
  have hg := measure_iUnion_null hl
  apply measure_mono_null _ (measure_union_null hd (measure_union_null he hg))
  rintro _ ⟨⟨x, hx, rfl⟩, hno⟩
  by_cases hbad : ∀ i, residual F (P i) (fderiv ℝ f x) ≠ 0
  · exact Or.inl ⟨x, ⟨hx, hbad⟩, rfl⟩
  right
  by_cases hxB : x ∈ B
  · exact Or.inl ⟨x, ⟨hx, hxB⟩, rfl⟩
  right
  push Not at hbad
  obtain ⟨i, hi⟩ := hbad
  have ht := (not_not.mp hxB) i (hA hx) hi
  have ho : f =ᶠ[𝓝 x] f ∘ through (P i) x := by
    by_contra hh
    exact hno ⟨x, ⟨hx, i, ht, hh⟩, rfl⟩
  exact mem_iUnion.mpr ⟨i, x, ⟨hx, ho⟩, rfl⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
lemma positive_witness (P : ι → E →L[ℝ] E)
    (hc : ν (f '' A \ f '' {x ∈ A | ∃ i, Witness f (P i) x}) = 0)
    (hn : ∀ B ⊆ A, μ B = 0 → ν (f '' B) = 0) (hp : ν (f '' A) ≠ 0) :
    ∃ i, μ {x ∈ A | Witness f (P i) x} ≠ 0 := by
  by_contra! hall
  have he : μ {x ∈ A | ∃ i, Witness f (P i) x} = 0 := by
    apply measure_mono_null _ (measure_iUnion_null hall)
    rintro x ⟨hx, i, hi⟩
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  apply hp
  apply measure_mono_null _ (measure_union_null hc (hn _ (fun _ hx => hx.1) he))
  intro y hy
  exact or_iff_not_imp_right.mpr fun hb => ⟨hy, hb⟩

end FlatJets
