import SharpFamilies
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.GroupTheory.OrderOfElement

/-!
## Cylinders of strict words in a general iid law

No word in the topological support is required to be an atom. Openness of
strict tests and of the identity coset converts a finite product into a
positive probability cylinder. Repetition deals with the finite quotient.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I G : Type*} [Group G]

/-- Product in chronological order in a finite quotient. -/
def state (q : I → G) (w : List I) := (w.reverse.map q).prod

theorem state_append (q : I → G) (u v : List I) :
    state q (u++v) = state q v * state q u := by simp [state]

theorem state_copies (q : I → G) (w : List I) (n : ℕ) :
    state q (List.replicate n w).flatten = state q w ^ n := by
  induction n with
  | zero => simp [state]
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,state_append,ih,pow_succ]

theorem read_more (w : ℕ → I) (n : ℕ) :
    readWord w (n+1) = w 0 :: readWord (fun i => w (i+1)) n := by
  rw [readWord,List.ofFn_succ]
  rfl

theorem time_indices (w : ℕ → I) (n : ℕ) : (List.range' 0 n).map w = readWord w n := by
  apply List.ext_getElem
  · simp [read_length]
  · intro i hi hj
    simp [readWord]

variable [TopologicalSpace I]

theorem continuous_state [TopologicalSpace G] [IsTopologicalGroup G]
    {q : I → G} (hq : Continuous q) (n : ℕ) :
    Continuous (fun w : ℕ → I => state q (readWord w n)) := by
  induction n with
  | zero => simp [state, readWord]; exact continuous_const
  | succ n ih =>
    have eq (i : I) (u : List I) : state q (i::u) = state q u * q i := by simp [state]
    simp only [read_more,eq]
    exact (ih.comp (continuous_pi fun i => continuous_apply (i+1))).mul
      (hq.comp (continuous_apply 0))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : I → V →L[ℝ] V}

theorem continuous_read (hT : Continuous T) (n : ℕ) :
    Continuous (fun w : ℕ → I => prodOp T (readWord w n)) := by
  induction n with
  | zero => simp [prodOp, readWord]; exact continuous_const
  | succ n ih =>
    simp only [read_more,prodOp]
    exact (ih.comp (continuous_pi fun i => continuous_apply (i+1))).mul
      (hT.comp (continuous_apply 0))

variable {J K : Type*} [Fintype J] [Fintype K] [Nonempty K]
    {W : J → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    {A : ∀ j, I → W j →L[ℝ] W j} {a : K → J → ℝ}

omit [TopologicalSpace I] in
theorem chronological (a : K → J → ℝ) (A : ∀ j, I → W j →L[ℝ] W j)
    (w : ℕ → I) (n : ℕ) :
    total a (fun j => A j ∘ w) n = jointCost A a (readWord w n) := by
  simp only [total,jointCost,cost,logOp,prod_map,time_indices]

variable [∀ j, Nontrivial (W j)]

theorem continuous_cost (hA : ∀ j, Continuous (A j))
    (inj : ∀ j i, Function.Injective (A j i)) (a : K → J → ℝ) (n : ℕ) :
    Continuous (fun w : ℕ → I => jointCost A a (readWord w n)) := by
  apply Continuous.finset_sup'_apply
  intro k _
  apply continuous_finset_sum
  intro j _
  apply continuous_const.mul
  exact (continuous_read (hA j) n).norm.log (fun w =>
    (norm_pos_iff.mpr (inj_nonzero (prod_inj (inj j) (readWord w n)))).ne')

variable [MeasurableSpace I] [OpensMeasurableSpace I]
    {p : Measure I} [IsProbabilityMeasure p]

theorem iid_support {f : ℕ → I} (h : ∀ i, f i ∈ p.support) :
    f ∈ (iid p).support := by
  rw [Measure.mem_support_iff_forall]
  intro U u
  rw [nhds_pi, Filter.mem_pi'] at u
  obtain ⟨s,t,nt,sub⟩ := u
  let o : ℕ → Set I := fun i => interior (t i)
  have small : Set.pi (s : Set ℕ) o ⊆ U := fun x hx =>
    sub fun i hi => interior_subset (hx i hi)
  refine lt_of_lt_of_le ?_ (measure_mono small)
  rw [iid, Measure.infinitePi_pi _ (fun i _ => isOpen_interior.measurableSet)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    ((Measure.mem_support_iff_forall _).mp (h i) _ (interior_mem_nhds.mpr (nt i))).ne')

theorem extend_word {w : List I} (ne : w ≠ []) (h : ∀ i ∈ w, i ∈ p.support) :
    ∃ f : ℕ → I, f ∈ (iid p).support ∧ readWord f w.length = w := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil w ne
  let f : ℕ → I := fun i => if hi : i < w.length then w.get ⟨i,hi⟩ else a
  refine ⟨f, iid_support (fun i => h _ ?_), ?_⟩
  · unfold f
    split
    · exact w.get_mem _
    · exact ha
  · change List.ofFn (fun i : Fin w.length => f i.val) = w
    have eq : (fun i : Fin w.length => f i.val) = w.get := funext fun i => dif_pos i.isLt
    rw [eq, List.ofFn_get]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℕ → I}

theorem cylinder [SecondCountableTopology I] [BorelSpace I]
    (law : MeasurePreserving w μ (iid p)) {u : List I}
    (ne : u ≠ []) (supp : ∀ i ∈ u, i ∈ p.support) {B : (ℕ → I) → Prop}
    (op : IsOpen {x | B x}) (hit : ∀ x, readWord x u.length = u → B x) :
    ∃ᶠ x in ae μ, B (w x) := by
  obtain ⟨f,hf,eq⟩ := extend_word ne supp
  have pos := (Measure.mem_support_iff_forall _).mp hf _ (op.mem_nhds (hit f eq))
  rw [← law.map_eq, Measure.map_apply law.measurable op.measurableSet] at pos
  intro bad
  rw [ae_iff] at bad
  simp only [not_not] at bad
  exact pos.ne' bad

end FlagRecovery.Barrier.Passage.Sharp
end
