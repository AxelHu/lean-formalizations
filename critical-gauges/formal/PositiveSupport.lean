import ReturnedLaw
import SharpTape

/-! Forgetting a real supplement need not preserve the support pointwise.
Transfer vanishing on the positive-sign part by open cylinders instead. -/
noncomputable section
open MeasureTheory Measure Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp FlagRecovery.Barrier.Address
open Critical.Shuffle
namespace Critical.Returns
variable {d : ℕ} {I G : Type} [Group G] {q : I → G} {r : List I → Torus d}

variable {J : Type}

theorem read_map (g : I → J) (x : ℕ → I) (n : ℕ) :
    readWord (g ∘ x) n = (readWord x n).map g := by simp [readWord,Function.comp_def]

theorem state_map (g : J → I) (q : I → G) (w : List J) :
    state q (w.map g) = state (q ∘ g) w := by simp [state,List.map_reverse]

theorem poly_cont {X : Type*} [TopologicalSpace X] {f : SLg (Fin d) → ℝ}
    (hf : Regular entries f) (g : X → SLg (Fin d))
    (cg : ∀ i j, Continuous fun x => g x i j) : Continuous fun x => f (g x) := by
  induction hf with
  | const a => exact continuous_const
  | coord i => exact cg _ _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

variable [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
  [TopologicalSpace J] [MeasurableSpace J] [SecondCountableTopology J]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  {μ : Measure J} [IsProbabilityMeasure μ]

theorem dense_projection (g : J → I) (mg : Measurable g)
    (hq : Continuous q) (C : List I → SLg (Fin d))
    (ct : ∀ n i j, Continuous fun x => C (readWord x n) i j)
    (dense : DenseIn entries (Set.range (fun w : Loop (μ.map g) q => C w.val))) :
    DenseIn entries (Set.range (fun w : Loop μ (q ∘ g) => C (w.val.map g))) := by
  haveI : IsProbabilityMeasure (μ.map g) := Measure.isProbabilityMeasure_map mg.aemeasurable
  intro z F hf zero
  apply dense z F hf
  rintro _ ⟨w,rfl⟩
  obtain ⟨x,hx,ex⟩ := extend_word w.property.1 w.property.2.1
  let n := w.val.length
  let U := {u : ℕ → I | state q (readWord u n) = 1 ∧ F (C (readWord u n)) ≠ 0}
  have op : IsOpen U := ((isOpen_discrete ({1} : Set G)).preimage
    (continuous_state hq n)).inter (isOpen_ne_fun (poly_cont hf _ (ct n)) continuous_const)
  by_contra bad
  have mem : x ∈ U := by
    unfold U n
    simp only [Set.mem_setOf_eq,ex]
    exact ⟨w.property.2.2,bad⟩
  have pos := (Measure.mem_support_iff_forall _).mp hx U (op.mem_nhds mem)
  have law : MeasurePreserving (fun u : ℕ → J => g ∘ u) (iid μ) (iid (μ.map g)) :=
    Tape.observe μ mg
  rw [← law.map_eq,Measure.map_apply law.measurable op.measurableSet] at pos
  have supp := typical_support (MeasurePreserving.id (iid μ))
  obtain ⟨u,good,hu⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne' (ae_restrict_of_ae supp)
  change state q (readWord (g ∘ u) n) = 1 ∧ F (C (readWord (g ∘ u) n)) ≠ 0 at good
  rw [read_map,state_map] at good
  have ne : readWord u n ≠ [] :=
    List.length_pos_iff.mp (by rw [read_length]; exact List.length_pos_iff.mpr w.property.1)
  exact good.2 (zero _ ⟨⟨_,ne,hu n,good.1⟩,rfl⟩)

end Critical.Returns
