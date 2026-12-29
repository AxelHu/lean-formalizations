import ConditionalLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic

/-! Independence of each future stream from a selected past, for the
joint law of the marks and letters (before disintegrating). -/
noncomputable section
open MeasureTheory ProbabilityTheory Measure Filter Topology Set Function
namespace Critical.Selected

variable {M : Type*} {A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableSpace P] [MeasurableSpace T]

def pack (z : (ℕ → M) × (ℕ → A)) (i : ℕ) := (z.1 i,z.2 i)

theorem packed (p : Measure (M × A)) [IsProbabilityMeasure p] :
    MeasurePreserving pack (marked p) (stream p) :=
  (show MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow M A ℕ)
    (stream p) (marked p) from ⟨(MeasurableEquiv.measurable _),rfl⟩).symm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {p : Measure A} [IsProbabilityMeasure p] {W : X → ℕ → A}

def pastOf (n : ℕ) (W : X → ℕ → A) (x : X) (i : Fin n) := W x i

def restOf (n : ℕ) (W : X → ℕ → A) (x : X) (i : ℕ) := W x (n+i)

theorem independent_letters (law : MeasurePreserving W μ (stream p)) :
    iIndepFun (fun i x => W x i) μ := by
  have m (i : ℕ) : Measurable (fun x => W x i) := (measurable_pi_apply i).comp law.measurable
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map m]
  have eq (i : ℕ) : μ.map (fun x => W x i) = p :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => p) i).comp law).map_eq
  simp only [eq]
  exact law.map_eq

theorem fresh_law (law : MeasurePreserving W μ (stream p)) (n : ℕ) :
    MeasurePreserving (restOf n W) μ (stream p) := by
  have m (i : ℕ) : Measurable (fun x => W x (n+i)) :=
    (measurable_pi_apply (n+i)).comp law.measurable
  have hp := (independent_letters law).precomp (show Injective (n+·) from
    fun _ _ h => Nat.add_left_cancel h)
  have eq (i : ℕ) : μ.map (fun x => W x (n+i)) = p :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => p) (n+i)).comp law).map_eq
  refine ⟨measurable_pi_lambda _ m,?_⟩
  simpa only [eq,stream] using (iIndepFun_iff_map_fun_eq_infinitePi_map m).mp hp

theorem fresh_indep (law : MeasurePreserving W μ (stream p)) (n : ℕ) :
    IndepFun (pastOf n W) (restOf n W) μ := by
  have m (i : ℕ) : Measurable (fun x => W x i) :=
    (measurable_pi_apply i).comp law.measurable
  apply IndepFun.indepFun_process (Y := fun i x => W x (n+i))
    (measurable_pi_lambda (pastOf n W) fun i => m i.val) (fun i => m (n+i))
  intro I
  let S := Finset.range n
  let T := I.image (n+·)
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hit
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hit
    exact (Finset.mem_range.mp hi).not_ge (Nat.le_add_right n j)
  have sep := (independent_letters law).indepFun_finset S T dis m
  let u (x : S → A) (i : Fin n) := x ⟨i,Finset.mem_range.mpr i.isLt⟩
  let v (x : T → A) (i : I) := x ⟨n+i.val,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩
  exact sep.comp (show Measurable u by unfold u; fun_prop)
    (show Measurable v by unfold v; fun_prop)

theorem marked_feasible [Nonempty A] [StandardBorelSpace A] [Countable A]
    (p : Measure (M × A)) [IsProbabilityMeasure p] :
    ∀ᵐ z ∂marked p, z.2 ∈ feasible (fun i => p.condKernel (z.1 i)) := by
  have mm : Measurable (fun z : A × M => p.condKernel z.2 {z.1}) :=
    measurable_from_prod_countable_right fun a =>
      Kernel.measurable_coe _ (measurableSet_singleton a)
  have h : MeasurableSet {z : (ℕ → M) × (ℕ → A) |
      z.2 ∈ feasible (fun i => p.condKernel (z.1 i))} := by
    change MeasurableSet {z : (ℕ → M) × (ℕ → A) | ∀ i, p.condKernel (z.1 i) {z.2 i} ≠ 0}
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    have mf : Measurable (fun z : (ℕ → M) × (ℕ → A) => (z.2 i,z.1 i)) := by fun_prop
    exact (measurableSet_singleton (0 : ENNReal)).compl.preimage (mm.comp mf)
  rw [← (marked p).disintegrate (marked p).condKernel]
  refine Measure.ae_compProd_of_ae_ae h ?_
  filter_upwards [(conditional_stream p).2] with m hm
  rw [hm]
  exact positive_letters _

end Critical.Selected
