import SharpPrimitive

/-!
## Realized diagonal matrices as first-return observations

A trace has a continuous formula for every deterministic length. A single
trace works for the whole support, not just almost every excursion.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I G V X Y : Type*} [TopologicalSpace I] [MeasurableSpace I]
  [Group G] {p : Measure I} {q : I → G}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {T : Loop p q → V →L[ℝ] V} {R : Loop p q → X →L[ℝ] X}
  {Q : Loop p q → Y →L[ℝ] Y}

structure Trace (T : Loop p q → V →L[ℝ] V) where
  append : Concatenates T
  read : ℕ → (ℕ → I) → V →L[ℝ] V
  continuous : ∀ n, Continuous (read n)
  fixed : ∀ n u v, (∀ i < n, u i = v i) → read n u = read n v
  on_word : ∀ n x (u : Loop p q), readWord x n = u.val → read n x = T u

def original_trace (p : Measure I) (q : I → G) {A : I → V →L[ℝ] V} (h : Continuous A) :
    Trace (fun u : Loop p q => prodOp A u.val) where
  append := fun u v w e => (congrArg (prodOp A) e).trans (prod_append A _ _)
  read n u := prodOp A (readWord u n)
  continuous n := continuous_read h n
  fixed _ _ _ eq := by rw [read_fixed eq]
  on_word _ _ _ eq := by rw [eq]

def Trace.left (h : Trace T) (e : Extension T R Q) : Trace R where
  append u v w eq := by
    ext x
    have same := e.on_left w x
    rw [h.append u v w eq,ContinuousLinearMap.mul_apply,e.on_left,e.on_left] at same
    simpa only [e.left_id,ContinuousLinearMap.mul_apply] using congrArg e.fst same.symm
  read n u := e.fst.comp ((h.read n u).comp e.left)
  continuous n := continuous_const.clm_comp ((h.continuous n).clm_comp continuous_const)
  fixed n u v eq := by rw [h.fixed n u v eq]
  on_word n x u eq := by
    ext y
    rw [h.on_word n x u eq,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,e.on_left,e.left_id]

def Trace.right (h : Trace T) (e : Extension T R Q) : Trace Q where
  append u v w eq := by
    ext y
    have same := e.on_right w (e.right y)
    rw [h.append u v w eq,ContinuousLinearMap.mul_apply,e.on_right,e.on_right,e.right_id] at same
    exact same.symm
  read n u := e.snd.comp ((h.read n u).comp e.right)
  continuous n := continuous_const.clm_comp ((h.continuous n).clm_comp continuous_const)
  fixed n u v eq := by rw [h.fixed n u v eq]
  on_word n x u eq := by
    ext y
    rw [h.on_word n x u eq,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,e.on_right,e.right_id]

def Trace.signal (h : Trace T) (u : ℕ → I) := h.read (firstReturn q u) u

variable [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

omit [MeasurableSpace I] in
theorem survive_open (hq : Continuous q) (n : ℕ) : IsOpen (survive q n) := by
  induction n with
  | zero =>
    rw [show survive q 0 = Set.univ from Set.eq_univ_of_forall fun _ _ pos le => by omega]
    exact isOpen_univ
  | succ n ih =>
    have eq : survive q (n+1) = survive q n ∩ {u | state q (readWord u (n+1)) ≠ 1} := by
      ext u
      constructor
      · intro h
        exact ⟨survive_anti q (Nat.le_succ _) h,h _ (Nat.succ_pos _) le_rfl⟩
      · rintro ⟨before,last⟩ k pk le
        rcases le.eq_or_lt with rfl | lt
        · exact last
        · exact before _ pk (Nat.le_of_lt_succ lt)
    rw [eq]
    exact ih.inter ((isOpen_discrete ({1} : Set G)ᶜ).preimage (continuous_state hq _))

theorem Trace.continuousAt (h : Trace T) (hq : Continuous q) {u : ℕ → I}
    (pos : 0 < firstReturn q u) : ContinuousAt h.signal u := by
  have op : IsOpen {x | firstReturn q x = firstReturn q u} := by
    obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [eq,first_slice]
    exact (survive_open hq _).inter
      ((isOpen_discrete ({1} : Set G)).preimage (continuous_state hq _))
  apply (h.continuous (firstReturn q u)).continuousAt.congr
  filter_upwards [op.mem_nhds (show u ∈ _ from rfl)] with x hx
  change firstReturn q x = firstReturn q u at hx
  rw [signal,hx]

variable [SecondCountableTopology I] [BorelSpace I]
  [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]

theorem Trace.reading (h : Trace T) (hq : Continuous q) :
    Reading q h.signal := by
  constructor
  · let g : (ℕ → I) × ℕ → V →L[ℝ] V := fun x => h.read x.2 x.1
    have mg : Measurable g :=
      measurable_from_prod_countable_left fun n => (h.continuous n).measurable
    exact mg.comp (measurable_id.prodMk (measurable_return hq))
  · intro u v pos eq
    have same : firstReturn q u = firstReturn q v := by
      obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      rw [e] at eq ⊢
      exact ((return_past hq n).fixed u v eq).mp e |>.symm
    rw [signal,signal,← same]
    exact h.fixed _ _ _ eq

variable [IsProbabilityMeasure p]

theorem Trace.in_support (h : Trace T) (hq : Continuous q) (u : Loop p q)
    (primitive : Primitive u) : T u ∈ ((iid p).map h.signal).support := by
  obtain ⟨x,hx,word⟩ := extend_word u.property.1 u.property.2.1
  have time := primitive_after primitive word
  have pos : 0 < firstReturn q x := time.symm ▸ List.length_pos_iff.mpr u.property.1
  have val : h.signal x = T u := by rw [signal,time,h.on_word _ _ _ word]
  rw [← val,Measure.mem_support_iff_forall]
  intro U mem
  have pre := h.continuousAt hq pos (interior_mem_nhds.mpr mem)
  have good := (Measure.mem_support_iff_forall _).mp hx (h.signal ⁻¹' interior U) pre
  refine lt_of_lt_of_le ?_ (measure_mono (interior_subset (s := U)))
  rw [Measure.map_apply (h.reading hq).measurable isOpen_interior.measurableSet]
  exact good

theorem Trace.strong_support (h : Trace T) (hq : Continuous q) (si : Strong T) :
    Strong (fun x : ((iid p).map h.signal).support => x.val) :=
  h.append.strong si fun u hu => ⟨⟨_,h.in_support hq u hu⟩,rfl⟩

end FlagRecovery.Barrier.Passage.Sharp
end
