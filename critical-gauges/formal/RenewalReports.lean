import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Countable reports and coding inequalities in bits. The proofs use
individual fibres so the target may be a countable set of maps. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

def bits (z : ℝ) := -Real.log z / Real.log 2

theorem bits_nonneg {z : ℝ} (h : 0 ≤ z) (u : z ≤ 1) : 0 ≤ bits z :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos h u)) log_two_pos.le

theorem gibbs_atom {w a q : ℝ} (hw : 0 ≤ w) (ha : w ≤ a) (hq : 0 ≤ q)
    (support : 0 < w → 0 < q) :
    w * (bits w - bits a) ≤ w * bits q + (a*q-w) / Real.log 2 := by
  have c := log_two_pos
  rcases hw.eq_or_lt with rfl|h
  · simp only [zero_mul,zero_add,sub_zero]
    exact div_nonneg (mul_nonneg ha hq) c.le
  have p := support h
  have e := h.trans_le ha
  have b := Real.log_le_sub_one_of_pos (div_pos (mul_pos e p) h)
  rw [Real.log_div (mul_pos e p).ne' h.ne',Real.log_mul e.ne' p.ne'] at b
  have d := mul_le_mul_of_nonneg_right b h.le
  rw [sub_mul (a*q/w) 1,div_mul_cancel₀ _ h.ne',one_mul] at d
  unfold bits
  field_simp
  linarith only [d]

end Renewal
end

/-! Countable exact observations. No assumption on the entropy of
the conditioning variable will be made. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace Renewal

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

structure Report (Ω I : Type*) [MeasurableSpace Ω] where
  read : Ω → I
  row : ∀ i, MeasurableSet {x | read x = i}

namespace Report
variable {X : Report Ω I} {Y : Report Ω J} {Z : Report Ω K}

instance : CoeFun (Report Ω I) (fun _ => Ω → I) := ⟨Report.read⟩

def fibre (X : Report Ω I) (i : I) := {x | X x = i}

theorem fibre_m (X : Report Ω I) (i : I) : MeasurableSet (X.fibre i) := X.row i

theorem separate (X : Report Ω I) : Pairwise (Function.onFun Disjoint X.fibre) :=
  fun _ _ h => disjoint_left.mpr fun _ hx hy => h (Eq.trans (Eq.symm hx) hy)

theorem cover (X : Report Ω I) : (⋃ i, X.fibre i) = univ :=
  eq_univ_of_forall (fun _ => mem_iUnion.mpr ⟨_,rfl⟩)

def pair (X : Report Ω I) (Y : Report Ω J) : Report Ω (I × J) where
  read x := (X x,Y x)
  row i := by
    obtain ⟨i,j⟩ := i
    simp only [Prod.mk.injEq]
    exact (X.row i).inter (Y.row j)

def pull (X : Report Ω I) {g : Δ → Ω} (mg : Measurable g) : Report Δ I where
  read x := X (g x)
  row i := mg (X.row i)

def point [MeasurableSpace I] [MeasurableSingletonClass I] {g : Ω → I} (m : Measurable g) :
    Report Ω I := ⟨g,fun i => m (measurableSet_singleton i)⟩

def mass (μ : Measure Ω) (X : Report Ω I) (i : I) := μ.real (X.fibre i)

def info (μ : Measure Ω) (X : Report Ω I) (x : Ω) := bits (mass μ X (X x))

def H (μ : Measure Ω) (X : Report Ω I) := ∫ x, info μ X x ∂μ

def FiniteCost (μ : Measure Ω) (X : Report Ω I) := Integrable (info μ X) μ

theorem nn (μ : Measure Ω) (X : Report Ω I) (i : I) : 0 ≤ mass μ X i := measureReal_nonneg

variable [Countable I]

theorem observe (X : Report Ω I) (P : I → Prop) : MeasurableSet {x | P (X x)} := by
  have e : {x | P (X x)} = ⋃ i : {i // P i}, X.fibre i := by
    ext x
    exact ⟨fun hx => mem_iUnion.mpr ⟨⟨_,hx⟩,rfl⟩,fun hx => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      change P (X x)
      rw [show X x = i.val from hi]
      exact i.property⟩
  rw [e]
  exact MeasurableSet.iUnion fun _ => X.row _

def post (X : Report Ω I) (f : I → J) : Report Ω J where
  read x := f (X x)
  row j := X.observe fun i => f i = j

theorem measurable (X : Report Ω I) [MeasurableSpace J] (g : I → J) :
    Measurable (fun x => g (X x)) := fun U _ => X.observe (fun i => g i ∈ U)

theorem info_m (μ : Measure Ω) (X : Report Ω I) : Measurable (info μ X) :=
  X.measurable (fun i => bits (mass μ X i))

omit [Countable I] in
theorem split (X : Report Ω I) (g : I → ℝ) (i : I) :
    (∫ x in X.fibre i, g (X x) ∂μ) = mass μ X i * g i := by
  have eq : EqOn (fun x => g (X x)) (fun _ => g i) (X.fibre i) :=
    fun _ hx => congrArg g hx
  rw [setIntegral_congr_fun (X.fibre_m i) eq,setIntegral_const,smul_eq_mul]
  rfl

theorem sum [IsFiniteMeasure μ] (X : Report Ω I) {g : I → ℝ}
    (h : Integrable (fun x => g (X x)) μ) :
    HasSum (fun i => mass μ X i * g i) (∫ x, g (X x) ∂μ) := by
  have r := hasSum_integral_iUnion X.fibre_m X.separate
    (h.integrableOn (s := ⋃ i, X.fibre i))
  change HasSum (fun i => ∫ x in X.fibre i, g (X x) ∂μ) _ at r
  simpa only [X.cover,setIntegral_univ,X.split g] using r

theorem int_of_sum [IsFiniteMeasure μ] (X : Report Ω I) {g : I → ℝ}
    (nn : ∀ i, 0 ≤ g i) (h : Summable (fun i => mass μ X i * g i)) :
    Integrable (fun x => g (X x)) μ := by
  have localInt (i : I) : IntegrableOn (fun x => g (X x)) (X.fibre i) μ :=
    (integrable_const (g i)).integrableOn.congr_fun
      (fun _ hx => congrArg g (Eq.symm hx)) (X.row i)
  have b : Summable (fun i => ∫ x in X.fibre i, ‖g (X x)‖ ∂μ) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (nn _),X.split g] using h
  simpa only [X.cover,integrableOn_univ] using
    integrableOn_iUnion_of_summable_integral_norm localInt b

variable [IsProbabilityMeasure μ]

theorem total (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I) :
    HasSum (mass μ X) 1 := by
  simpa using X.sum (g := fun _ => 1) (μ := μ) (integrable_const _)

omit [Countable I] in
theorem bits_nn (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I) (i : I) :
    0 ≤ bits (mass μ X i) := bits_nonneg measureReal_nonneg measureReal_le_one

theorem live (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I) :
    ∀ᵐ x ∂μ, 0 < mass μ X (X x) := by
  have h : ∀ᵐ x ∂μ, ∀ i, X x = i → 0 < mass μ X i := by
    apply ae_all_iff.mpr
    intro i
    by_cases pos : 0 < mass μ X i
    · exact Eventually.of_forall fun _ _ => pos
    have hz : μ (X.fibre i) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (le_antisymm (le_of_not_gt pos) measureReal_nonneg)
    have stop : ∀ᵐ x ∂μ, X x ≠ i := ae_iff.mpr (by simpa only [ne_eq,not_not,fibre] using hz)
    exact stop.mono fun _ e h => (e h).elim
  exact h.mono fun _ h => h _ rfl

end Report

end Renewal
end

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace Renewal

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

namespace Report
variable {X : Report Ω I} {Y : Report Ω J} {Z : Report Ω K}

theorem bits_le {a b : ℝ} (ha : 0 < a) (le : a ≤ b) : bits b ≤ bits a :=
  div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log ha le)) log_two_pos.le

theorem bits_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bits (a*b) = bits a + bits b := by
  rw [bits,bits,bits,Real.log_mul ha.ne' hb.ne']
  ring

theorem witness [IsFiniteMeasure μ] {i : I} (h : 0 < mass μ X i)
    {P : Ω → Prop} (ae : ∀ᵐ x ∂μ, P x) : ∃ x, X x = i ∧ P x := by
  by_contra! bad
  exact h.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    (measure_mono_null (fun x hx => bad x hx) (ae_iff.mp ae)))

variable [Countable I] [IsProbabilityMeasure μ]

theorem predict {q : I → ℝ} (nnq : ∀ i, 0 ≤ q i) (sumq : HasSum q 1)
    {f : Ω → ℝ} (it : Integrable f μ)
    (eq : ∀ᵐ x ∂μ, 0 < q (X x) ∧ bits (q (X x)) = f x) :
    FiniteCost μ X ∧ H μ X ≤ ∫ x, f x ∂μ := by
  have fe : (fun x => bits (q (X x))) =ᵐ[μ] f := eq.mono fun _ hx => hx.2
  have ip : Integrable (fun x => bits (q (X x))) μ := it.congr fe.symm
  have sp := X.sum (g := fun i => bits (q i)) ip
  have m := total μ X
  have d := sp.add ((sumq.sub m).div_const (Real.log 2))
  have le (i : I) : mass μ X i * bits (mass μ X i) ≤
      mass μ X i * bits (q i) + (q i - mass μ X i) / Real.log 2 := by
    have pos : 0 < mass μ X i → 0 < q i := by
      intro h
      obtain ⟨x,rfl,hx⟩ := witness h eq
      exact hx.1
    simpa [bits] using gibbs_atom (nn μ X i)
      (show mass μ X i ≤ 1 from measureReal_le_one) (nnq i) pos
  have sum := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (nn μ X i) (bits_nn μ X i)) le d.summable
  have cost : FiniteCost μ X := X.int_of_sum (bits_nn μ X) sum
  refine ⟨cost,?_⟩
  have price := X.sum (g := fun i => bits (mass μ X i)) cost
  have r := hasSum_le le price d
  simp only [sub_self,zero_div,add_zero] at r
  exact r.trans_eq (integral_congr_ae fe)

variable [Countable J]

theorem combined (x : FiniteCost μ X) (y : FiniteCost μ Y) :
    FiniteCost μ (X.pair Y) ∧ H μ (X.pair Y) ≤ H μ X + H μ Y := by
  let q := fun i : I × J => mass μ X i.1 * mass μ Y i.2
  have sq : Summable q := (total μ X).summable.mul_of_nonneg
    (total μ Y).summable (nn μ X) (nn μ Y)
  have totalq : HasSum q 1 := by
    convert sq.hasSum using 1
    rw [sq.tsum_prod]
    simp only [q,tsum_mul_left,(total μ Y).tsum_eq,mul_one,(total μ X).tsum_eq]
  have it : Integrable (fun u => info μ X u + info μ Y u) μ := Integrable.add x y
  have eq : ∀ᵐ u ∂μ, 0 < q (X.pair Y u) ∧
      bits (q (X.pair Y u)) = info μ X u + info μ Y u := by
    filter_upwards [live μ X,live μ Y] with u a b
    exact ⟨mul_pos a b,bits_mul a b⟩
  have r := predict (X := X.pair Y) (μ := μ) (fun _ =>
    mul_nonneg (nn μ X _) (nn μ Y _)) totalq it eq
  rwa [integral_add x y] at r

theorem finer (c : FiniteCost μ X)
    (e : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, X y = X x → Y y = Y x) :
    FiniteCost μ Y ∧ H μ Y ≤ H μ X := by
  have le : ∀ᵐ x ∂μ, info μ Y x ≤ info μ X x := by
    filter_upwards [e,live μ X] with x eq h
    exact bits_le h (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae eq))
  have i : FiniteCost μ Y := Integrable.mono_nonneg c (info_m μ Y).aestronglyMeasurable
    (Eventually.of_forall fun _ => bits_nn μ Y _) le
  exact ⟨i,integral_mono_ae i c le⟩

end Report

end Renewal
end
