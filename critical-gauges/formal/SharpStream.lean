import SharpRenew

/-!
## Independent return observations

The entire sequence of return observations has product law. A return
observation may record all the letters of the excursion, even if the
original law is continuous. This is stronger than pairwise independence
of the lengths used by the law of large numbers.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {X D : Type*} [MeasurableSpace X] [MeasurableSpace D]
    {μ : Measure X} {ν : Measure D} {f : X → X} {g : X → D}

def stream (f : X → X) (g : X → D) (x : X) (i : ℕ) := g (f^[i] x)

theorem stream_measurable (mf : Measurable f) (mg : Measurable g) :
    Measurable (stream f g) :=
  measurable_pi_lambda _ fun i => mg.comp (mf.iterate i)

omit [MeasurableSpace X] [MeasurableSpace D] in
theorem stream_eq (f : X → X) (g : X → D) (x : X) :
    stream f g x = prepend (g x) (stream f g (f x)) := by
  funext i
  cases i <;> rfl

theorem stream_law [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (mf : MeasurePreserving f μ μ) (mg : MeasurePreserving g μ ν)
    (ind : IndepFun g f μ) :
    MeasurePreserving (stream f g) μ (iid ν) := by
  classical
  have ms := stream_measurable mf.measurable mg.measurable
  refine ⟨ms, ?_⟩
  have boxes (n : ℕ) (s : Finset ℕ) (sub : s ⊆ range n)
      (t : ℕ → Set D) (mt : ∀ i, MeasurableSet (t i)) :
      μ (stream f g ⁻¹' ((s : Set ℕ).pi t)) = iid ν ((s : Set ℕ).pi t) := by
    induction n generalizing s t with
    | zero =>
      have emp : s = ∅ := by simpa using sub
      simp [emp]
    | succ n ih =>
      let L := if 0 ∈ s then t 0 else Set.univ
      let B := ((before s : Set ℕ).pi (fun i => t (i+1)))
      have ml : MeasurableSet L := by unfold L; split <;> simp [mt]
      have mb : MeasurableSet B := MeasurableSet.pi (before s).countable_toSet
        (fun i _ => mt (i+1))
      have eq : stream f g ⁻¹' ((s : Set ℕ).pi t) =
          g ⁻¹' L ∩ f ⁻¹' (stream f g ⁻¹' B) := by
        ext x
        rw [Set.mem_preimage,stream_eq f g x]
        change (g x,stream f g (f x)) ∈
          ((fun a : D × (ℕ → D) => prepend a.1 a.2) ⁻¹' ((s : Set ℕ).pi t)) ↔ _
        rw [pre_box]
        rfl
      have dec : before s ⊆ range n := by
        intro i hi
        exact mem_range.mpr (Nat.lt_of_succ_lt_succ
          (mem_range.mp (sub (mem_before.mp hi))))
      have tail : μ (stream f g ⁻¹' B) = iid ν B := ih _ dec _ fun i => mt (i+1)
      rw [eq,ind.measure_inter_preimage_eq_mul _ _ ml (ms mb),
        mg.measure_preimage ml.nullMeasurableSet,
        mf.measure_preimage (ms mb).nullMeasurableSet,tail]
      have m : MeasurableSet ((s : Set ℕ).pi t) :=
        MeasurableSet.pi s.countable_toSet (fun i _ => mt i)
      symm
      calc
        _ = ((ν.prod (iid ν)).map (fun x => prepend x.1 x.2)) ((s : Set ℕ).pi t) :=
          congrArg (fun ρ : Measure (ℕ → D) => ρ ((s : Set ℕ).pi t)) (iid_prepend ν).symm
        _ = _ := by rw [Measure.map_apply measurable_prepend m,pre_box,Measure.prod_prod]
  refine Measure.eq_infinitePi _ fun s t h => ?_
  have sub : s ⊆ range (s.sup id + 1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  rw [Measure.map_apply ms (MeasurableSet.pi s.countable_toSet (fun i _ => h i)),
    boxes _ _ sub t h,iid,Measure.infinitePi_pi _ (fun i _ => h i)]

variable {I G : Type*}
  [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
  {p : Measure I} [IsProbabilityMeasure p] {y : (ℕ → I) → D}
  [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  [Finite G] {q : I → G}

/-- A return observation depends only on the letters of the excursion. -/
structure Reading (q : I → G) (y : (ℕ → I) → D) : Prop where
  measurable : Measurable y
  determined : ∀ u v, 0 < firstReturn q u →
    (∀ i < firstReturn q u, u i = v i) → y u = y v

theorem Reading.independent (h : Reading q y) (hq : Continuous q) (p : Measure I)
    [IsProbabilityMeasure p] : IndepFun y (advance q) (iid p) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [(advance_law hq p).measure_preimage ht.nullMeasurableSet]
  apply renewal hq p _ ht
  intro n
  refine ⟨(h.measurable hs).inter (return_past hq n).measurable,?_⟩
  intro u v eq
  have step := (return_past hq n).fixed u v eq
  simp only [Set.mem_inter_iff,Set.mem_preimage,slice,Set.mem_setOf] at step ⊢
  by_cases same : firstReturn q u = n+1
  · have val := h.determined u v (by omega) (by rwa [same])
    simp [val,same,step.mp same]
  · simp [same,not_iff_not.mpr step |>.mp same]

theorem Reading.law (h : Reading q y) (hq : Continuous q) (p : Measure I)
    [IsProbabilityMeasure p] [IsProbabilityMeasure ((iid p).map y)] :
    MeasurePreserving (stream (advance q) y) (iid p) (iid ((iid p).map y)) :=
  stream_law (advance_law hq p) ⟨h.measurable,rfl⟩ (h.independent hq p)

end FlagRecovery.Barrier.Passage.Sharp
end
