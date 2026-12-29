import SharpFirst

/-!
## The law after a return

Split an event by the positive values of the stopping time. Conditioning
on such a slice leaves the later letters independent and identically
distributed. No filtration independence at a random time is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I G : Type*} [Group G] {q : I → G}

def advance (q : I → G) (u : ℕ → I) := rest (firstReturn q u) u

def slice (q : I → G) (n : ℕ) := {u | firstReturn q u = n+1}

variable [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
  {p : Measure I} [IsProbabilityMeasure p] {A B : Set (ℕ → I)}
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

theorem measurable_advance (hq : Continuous q) : Measurable (advance q) := by
  let g : (ℕ → I) × ℕ → (ℕ → I) := fun t => rest t.2 t.1
  have mg : Measurable g := measurable_from_prod_countable_left measurable_rest
  exact mg.comp (measurable_id.prodMk (measurable_return hq))

variable [Finite G]

theorem split_mass (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p]
    (meas : ∀ n, MeasurableSet (A ∩ slice q n)) :
    iid p A = ∑' n, iid p (A ∩ slice q n) := by
  have cover : A =ᵐ[iid p] ⋃ n, A ∩ slice q n := by
    filter_upwards [returns_ae hq p] with u pos
    apply propext
    change u ∈ A ↔ u ∈ ⋃ n, A ∩ slice q n
    simp only [Set.mem_iUnion,Set.mem_inter_iff,slice,Set.mem_setOf]
    exact ⟨fun h => ⟨firstReturn q u - 1,h,by omega⟩,fun ⟨_,h,_⟩ => h⟩
  rw [measure_congr cover]
  apply measure_iUnion _ meas
  intro i j ne
  exact Set.disjoint_left.mpr fun _ x y =>
    ne (Nat.succ.inj (x.2.symm.trans y.2))

theorem renewal (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p]
    (start : ∀ n, PastEvent (A ∩ slice q n) (n+1)) (future : MeasurableSet B) :
    iid p (A ∩ advance q ⁻¹' B) = iid p A * iid p B := by
  have split (n : ℕ) :
      (A ∩ advance q ⁻¹' B) ∩ slice q n = (A ∩ slice q n) ∩ rest (n+1) ⁻¹' B := by
    ext u
    by_cases h : firstReturn q u = n+1 <;> simp [advance,slice,h]
  have meas (n : ℕ) : MeasurableSet ((A ∩ advance q ⁻¹' B) ∩ slice q n) := by
    rw [split]
    exact (start n).measurable.inter ((measurable_rest _) future)
  rw [split_mass hq p meas,split_mass hq p (fun n => (start n).measurable),
    ← ENNReal.tsum_mul_right]
  exact tsum_congr fun n => by rw [split,fresh p (start n) future]

theorem advance_law (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p] :
    MeasurePreserving (advance q) (iid p) (iid p) := by
  refine ⟨measurable_advance hq,?_⟩
  ext B b
  rw [Measure.map_apply (measurable_advance hq) b]
  have all (n : ℕ) : PastEvent (Set.univ ∩ slice q n) (n+1) := by
    rw [Set.univ_inter]
    exact return_past hq n
  simpa using renewal hq p all b

theorem length_independent (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p] :
    IndepFun (firstReturn q) (advance q) (iid p) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [(advance_law hq p).measure_preimage ht.nullMeasurableSet]
  apply renewal hq p _ ht
  intro n
  constructor
  · exact ((measurable_return hq) hs).inter (return_past hq n).measurable
  · intro u v fix
    have eq := (return_past hq n).fixed u v fix
    simp only [Set.mem_inter_iff,Set.mem_preimage,slice,Set.mem_setOf] at eq ⊢
    exact ⟨fun ⟨h,e⟩ => ⟨by rwa [eq.mp e,← e],eq.mp e⟩,
      fun ⟨h,e⟩ => ⟨by rwa [eq.mpr e,← e],eq.mpr e⟩⟩

end FlagRecovery.Barrier.Passage.Sharp
end
