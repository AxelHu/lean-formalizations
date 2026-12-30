import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Dirac
import CutOverlaps.JunctionLocalization
import CutOverlaps.JunctionStates
import CutOverlaps.LineBernoulli
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import CountableLine.Maps

/-! # The first marked block and its stationary law -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

variable {A Z : Type*}

private def listSplit (A : Type*) : Unit ⊕ (A × List A) ≃ List A where
  toFun
    | .inl _ => []
    | .inr (i,w) => i :: w
  invFun
    | [] => .inl ()
    | i :: w => .inr (i,w)
  left_inv x := by cases x <;> rfl
  right_inv w := by cases w <;> rfl

theorem lists (f : List A → ℝ≥0∞) :
    ∑' w, f w = f [] + ∑' i, ∑' w, f (i :: w) := by
  rw [← (listSplit A).tsum_eq f, ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.tsum_prod']
  simp [listSplit]

def weight (p : A → ℝ≥0∞) : List A → ℝ≥0∞
  | [] => 1
  | i :: w => p i * weight p w

def scan (g : A → Z → Z) : List A → Z → Z
  | [] => id
  | i :: w => scan g w ∘ g i

/-- Unroll a defective probability recursion without assuming that
the series of its path weights has finite mass. -/
theorem unroll (g : A → Z → Z) {p : A → ℝ≥0∞} {r v : Z → ℝ≥0∞}
    (defect : ∑' i, p i < 1) (bound : ∀ z, v z ≤ 1)
    (step : ∀ z, v z = r z + ∑' i, p i * v (g i z)) (z : Z) :
    v z = ∑' w : List A, weight p w * r (scan g w z) := by
  let a := fun (n : ℕ) (x : Z) (w : List A) =>
    if w.length < n then weight p w * r (scan g w x) else 0
  have trunc (n : ℕ) (x : Z) :
      (∑' w, a (n+1) x w) = r x + ∑' i, p i * ∑' w, a n (g i x) w := by
    rw [lists]
    congr 1
    · simp [a,weight,scan]
    apply tsum_congr
    intro i
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro w
    simp [a,weight,scan,mul_assoc]
  let q := ∑' i, p i
  have bounds (n : ℕ) (x : Z) :
      (∑' w, a n x w) ≤ v x ∧ v x ≤ (∑' w, a n x w) + q ^ n := by
    induction n generalizing x with
    | zero => simpa [a] using bound x
    | succ n ih =>
      rw [trunc,step x]
      constructor
      · exact add_le_add le_rfl (ENNReal.tsum_le_tsum fun i =>
          mul_le_mul_of_nonneg_left (ih (g i x)).1 (zero_le _))
      rw [add_assoc,pow_succ',show q = ∑' i, p i from rfl,← ENNReal.tsum_mul_right,
        ← ENNReal.tsum_add]
      apply add_le_add le_rfl
      apply ENNReal.tsum_le_tsum
      intro i
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (ih (g i x)).2 (zero_le _)
  apply le_antisymm
  · have lim := tendsto_const_nhds (x := ∑' w, weight p w * r (scan g w z)) |>.add
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one defect)
    rw [add_zero] at lim
    apply ge_of_tendsto lim
    filter_upwards with n
    exact (bounds n z).2.trans (add_le_add (ENNReal.tsum_le_tsum fun w => by
      simp [a]; split <;> simp) le_rfl)
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let n := s.sup List.length + 1
  have eq : (∑ w ∈ s, weight p w * r (scan g w z)) = ∑ w ∈ s, a n z w := by
    apply Finset.sum_congr rfl
    intro w hw
    have h : w.length < n := Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hw)
    simp [a,h]
  rw [eq]
  exact (ENNReal.sum_le_tsum s).trans (bounds n z).1

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

variable {A X Y : Type*}

/-- The marked letter has probability t. The remaining probabilities
are unnormalised. In particular an empty intervening word is allowed. -/
structure Blocks (A : Type*) where
  t : ℝ≥0∞
  p : A → ℝ≥0∞
  mark : 0 < t
  pos : ∀ i, 0 < p i
  total : t + ∑' i, p i = 1

namespace Blocks

variable (d : Blocks A)

theorem short : ∑' i, d.p i < 1 := by
  by_contra! h
  have bad := (add_le_add (le_refl d.t) h).trans_eq d.total
  exact (ENNReal.lt_add_right (by simp : (1:ℝ≥0∞) ≠ ∞) d.mark.ne').not_ge
    (by rwa [add_comm])

def mass (w : List A) : ℝ≥0∞ := weight d.p w * d.t

theorem mass_pos (w : List A) : 0 < d.mass w := by
  apply ENNReal.mul_pos _ d.mark.ne'
  apply ne_of_gt
  induction w with
  | nil => exact one_pos
  | cons i w ih => exact ENNReal.mul_pos (d.pos i).ne' ih.ne'

theorem total_mass : ∑' w, d.mass w = 1 := by
  exact (unroll (fun _ : A => id) (Z := Unit) (r := fun _ => d.t) (v := fun _ => 1)
    d.short (fun _ => le_rfl) (fun _ => by simpa using d.total.symm) ()).symm

theorem mass_fin (w : List A) : d.mass w ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum (f := d.mass) w).trans_eq d.total_mass)

theorem t_fin : d.t ≠ ∞ := by simpa [mass,weight] using d.mass_fin []

theorem p_fin (i : A) : d.p i ≠ ∞ :=
  ((ENNReal.le_tsum (f := d.p) i).trans_lt d.short).ne_top

variable [MeasurableSpace (List A)]

def law : Measure (List A) := Measure.sum fun w => d.mass w • Measure.dirac w

instance law_probability : IsProbabilityMeasure d.law where
  measure_univ := by
    rw [law,Measure.sum_apply _ MeasurableSet.univ]
    simpa [Measure.smul_apply] using d.total_mass

theorem law_atom [MeasurableSingletonClass (List A)] (w : List A) :
    d.law {w} = d.mass w := by
  rw [law,Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single w]
  · simp [Measure.smul_apply]
  intro j hj
  simp [Measure.smul_apply,hj]

end Blocks

def branch (f : A → X → X) : List A → X → X
  | [] => id
  | i :: w => f i ∘ branch f w

variable [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {f : A → X → X} {c : Y → X}

theorem branch_meas (mf : ∀ i, Measurable (f i)) (w : List A) : Measurable (branch f w) := by
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact (mf i).comp ih

/-- Regenerate at the first mark using only the one-block equation.
The summands are measures on the original space. -/
theorem expand [IsProbabilityMeasure μ] (d : Blocks A)
    (mf : ∀ i, Measurable (f i)) (mc : Measurable c)
    (stat : μ = d.t • ν.map c + Measure.sum fun i => d.p i • μ.map (f i)) :
    μ = Measure.sum fun w => d.mass w • ν.map (branch f w ∘ c) := by
  let Z := {s : Set X // MeasurableSet s}
  let g : A → Z → Z := fun i s => ⟨f i ⁻¹' s.val, mf i s.property⟩
  let v : Z → ℝ≥0∞ := fun s => μ s.val
  let r : Z → ℝ≥0∞ := fun s => d.t * ν (c ⁻¹' s.val)
  have step (s : Z) : v s = r s + ∑' i, d.p i * v (g i s) := by
    have eq := congrArg (fun m : Measure X => m s.val) stat
    simp only [Measure.add_apply,Measure.sum_apply _ s.property,Measure.smul_apply,
      smul_eq_mul,Measure.map_apply mc s.property,Measure.map_apply (mf _) s.property] at eq
    exact eq
  have scan_pre (w : List A) (s : Z) : (scan g w s).val = branch f w ⁻¹' s.val := by
    induction w generalizing s with
    | nil => rfl
    | cons i w ih => exact ih (g i s)
  ext s ms
  rw [Measure.sum_apply _ ms,show μ s = v ⟨s,ms⟩ from rfl,
    unroll g (v := v) (r := r) d.short (fun _ => prob_le_one) step ⟨s,ms⟩]
  apply tsum_congr
  intro w
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply ((branch_meas mf w).comp mc) ms,
    Blocks.mass,mul_assoc]
  dsimp only [r]
  rw [scan_pre]
  rfl

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

variable {A : Type*}

namespace Blocks

variable (d : Blocks A)

theorem mass_cons (i : A) (w : List A) : d.mass (i :: w) = d.p i * d.mass w := by
  simp only [mass,weight,mul_assoc]

/-- Renewal inequality for an arbitrary nonnegative cost with a
subadditive one-letter increment. Only the sum of costs is truncated,
not the run alphabet. -/
theorem cost_bound (k : List A → ℝ≥0∞) (c : A → ℝ≥0∞)
    (finite : ∀ w, k w ≠ ∞)
    (step : ∀ i w, k (i :: w) ≤ c i + k w) :
    d.t * (∑' w, d.mass w * k w) ≤ d.t * k [] + ∑' i, d.p i * c i := by
  let q := ∑' i, d.p i
  have cut (K : ℝ≥0∞) (fin : K ≠ ∞) :
      d.t * (∑' w, d.mass w * min (k w) K) ≤ d.t * k [] + ∑' i, d.p i * c i := by
    let M := ∑' w, d.mass w * min (k w) K
    have short : M ≠ ∞ := by
      apply ne_top_of_le_ne_top fin
      calc
        _ ≤ ∑' w, d.mass w * K := ENNReal.tsum_le_tsum fun w =>
          mul_le_mul_of_nonneg_left (min_le_right _ _) (zero_le _)
        _ = K := by rw [ENNReal.tsum_mul_right,d.total_mass,one_mul]
    have bound (i : A) :
        (∑' w, d.mass (i :: w) * min (k (i :: w)) K) ≤ d.p i * c i + d.p i * M := by
      calc
        _ ≤ ∑' w, (d.mass w * (d.p i * c i) + d.p i * (d.mass w * min (k w) K)) := by
          apply ENNReal.tsum_le_tsum
          intro w
          have e : min (k (i :: w)) K ≤ c i + min (k w) K := by
            rcases le_total (k w) K with h | h
            · rw [min_eq_left h]
              exact (min_le_left _ _).trans (step _ _)
            rw [min_eq_right h]
            exact (min_le_right _ _).trans le_add_self
          rw [mass_cons]
          exact (mul_le_mul_of_nonneg_left e (zero_le _)).trans_eq (by ring)
        _ = _ := by rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,d.total_mass,one_mul,
          ENNReal.tsum_mul_left]
    apply ENNReal.le_of_add_le_add_right
      (ENNReal.mul_ne_top (ne_of_lt (d.short.trans (by simp))) short : q * M ≠ ∞)
    change d.t * M + q * M ≤ _
    rw [← add_mul,show d.t + q = 1 from d.total,one_mul,add_assoc]
    calc
      M = _ := lists (fun w => d.mass w * min (k w) K)
      _ ≤ d.t * k [] + ∑' i, (d.p i * c i + d.p i * M) := by
        apply add_le_add _ (ENNReal.tsum_le_tsum bound)
        rw [show d.mass [] = d.t from one_mul _]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (zero_le _)
      _ = _ := by rw [ENNReal.tsum_add,ENNReal.tsum_mul_right]
  rw [← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let K := s.sup k
  have fin : K ≠ ∞ := by
    apply ne_of_lt
    exact (Finset.sup_lt_iff (bot_lt_top : (⊥:ℝ≥0∞) < ⊤)).mpr fun w _ => lt_top_iff_ne_top.mpr (finite w)
  calc
    _ = ∑ w ∈ s, d.t * (d.mass w * min (k w) K) := by
      exact Finset.sum_congr rfl fun w hw => by rw [min_eq_left (Finset.le_sup (f := k) hw)]
    _ ≤ ∑' w, d.t * (d.mass w * min (k w) K) := ENNReal.sum_le_tsum _
    _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact cut K fin

/-- Exact renewal cost, including the charge for the final mark.
The mean on the right may be infinite. -/
theorem cost_eq (k : List A → ℝ≥0∞) (c : A → ℝ≥0∞)
    (finite : ∀ w, k w ≠ ∞)
    (step : ∀ i w, k (i :: w) = c i + k w) :
    d.t * (∑' w, d.mass w * k w) = d.t * k [] + ∑' i, d.p i * c i := by
  apply le_antisymm (d.cost_bound k c finite (fun i w => (step i w).le))
  let M := ∑' w, d.mass w * k w
  by_cases h : M = ∞
  · change _ ≤ d.t * M
    rw [h, ENNReal.mul_top d.mark.ne']
    exact le_top
  let q := ∑' i, d.p i
  apply ENNReal.le_of_add_le_add_right (show q * M ≠ ∞ from
    ENNReal.mul_ne_top (ne_of_lt (d.short.trans (by simp))) h)
  change _ ≤ d.t * M + q * M
  rw [← add_mul,show d.t + q = 1 from d.total,one_mul,add_assoc,
    show q = ∑' i, d.p i from rfl,← ENNReal.tsum_mul_right,← ENNReal.tsum_add]
  conv_rhs => rw [show M = _ from lists (fun w => d.mass w * k w),show d.mass [] = d.t from one_mul _]
  apply add_le_add le_rfl
  apply ENNReal.tsum_le_tsum
  intro i
  apply le_of_eq
  calc
    _ = ∑' w, (d.mass w * (d.p i * c i) + d.p i * (d.mass w * k w)) := by
      rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,d.total_mass,one_mul,ENNReal.tsum_mul_left]
    _ = ∑' w, d.mass (i :: w) * k (i :: w) := by
      apply tsum_congr
      intro w
      rw [mass_cons, step]
      ring

end Blocks

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

namespace Blocks

variable {A : Type*} (d : Blocks A) [MeasurableSpace (List A)]
    [MeasurableSingletonClass (List A)]

/-- Finite alphabet before the cut. A charge that grows by a
bounded amount at each letter is integrable after the cut. -/
theorem integrable [Finite A] (k : List A → ℝ) (c : A → ℝ)
    (step : ∀ i w, k (i :: w) = c i + k w) : Integrable k d.law := by
  have bound := d.cost_bound (fun w => ‖k w‖ₑ) (fun i => ‖c i‖ₑ)
    (fun _ => enorm_ne_top) (fun i w => by dsimp only; rw [step]; exact enorm_add_le _ _)
  have fin : d.t * (∑' w, d.mass w * ‖k w‖ₑ) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top d.t_fin
      enorm_ne_top,?_⟩) bound
    letI := Fintype.ofFinite A
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top (d.p_fin i) enorm_ne_top
  refine ⟨(measurable_of_countable k).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm,lintegral_countable']
  simp_rw [law_atom,mul_comm (‖k _‖ₑ)]
  exact lt_top_iff_ne_top.mpr (fun h => fin (by rw [h,ENNReal.mul_top d.mark.ne']))

theorem entropy [Finite A] :
    Integrable (fun w => bits (d.law.real {w})) d.law := by
  apply d.integrable _ (fun i => bits (d.p i).toReal)
  intro i w
  rw [Measure.real,Measure.real,law_atom,law_atom,mass_cons,ENNReal.toReal_mul]
  exact Report.bits_mul (ENNReal.toReal_pos (d.pos i).ne' (d.p_fin i))
    (ENNReal.toReal_pos (d.mass_pos w).ne' (d.mass_fin w))

/-- Mean number of blocks, counting the closing mark. -/
theorem duration [Countable A] :
    d.t * (∫⁻ w, ((w.length : ℝ≥0∞) + 1) ∂d.law) = 1 := by
  rw [lintegral_countable']
  simp_rw [law_atom,mul_comm ((_ : List A).length + 1 : ℝ≥0∞)]
  have eq := d.cost_eq (fun w => (w.length : ℝ≥0∞) + 1) (fun _ => 1)
    (fun _ => by finiteness) (fun i w => by
      dsimp only
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (w.length : ℝ≥0∞) 1, add_assoc,add_comm (w.length : ℝ≥0∞) 1])
  exact eq.trans (by simpa using d.total)

end Blocks

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Line

variable {A X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace X] {f : A → X → X} {p : Measure A} {μ : Measure X}
    [IsProbabilityMeasure p] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure p] in
/-- The usual countable invariance equation as a law on a pair. -/
theorem stationary (mf : ∀ i, Measurable (f i))
    (eq : μ = Measure.sum (fun i => p {i} • μ.map (f i))) :
    MeasurePreserving (Function.uncurry f) (p.prod μ) μ := by
  have m : Measurable (Function.uncurry f) := measurable_from_prod_countable_right mf
  refine ⟨m,?_⟩
  ext s hs
  rw [Measure.map_apply m hs,Measure.prod_apply (m hs),lintegral_countable']
  conv_rhs => rw [eq,Measure.sum_apply _ hs]
  apply tsum_congr
  intro i
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (mf i) hs,mul_comm]
  rfl

def walk (f : A → X → X) (n : ℕ) (z : Path A × X) := branch f (chunk n z.1) z.2

theorem walk_m (mf : ∀ i, Measurable (f i)) (n : ℕ) : Measurable (walk f n) := by
  letI : MeasurableSpace (List A) := ⊤
  letI : MeasurableSingletonClass (List A) := ⟨fun _ => trivial⟩
  have m : Measurable (chunk n : Path A → List A) :=
    fun s _ => chunk_m n (· ∈ s)
  have g : Measurable (Function.uncurry (branch f)) :=
    measurable_from_prod_countable_right (branch_meas mf)
  exact g.comp ((m.comp measurable_fst).prodMk measurable_snd)

omit [MeasurableSpace A] [MeasurableSpace X] [MeasurableSingletonClass A] [Countable A] in
theorem last_letter (f : A → X → X) (w : List A) (i : A) (x : X) :
    branch f (w ++ [i]) x = branch f w (f i x) := by
  induction w with
  | nil => rfl
  | cons j w ih => exact congrArg (f j) ih

/-- Draw the endpoint independently. One more symbol can be moved
from the independent part of the path into this endpoint. -/
theorem walk_preserving (mf : ∀ i, Measurable (f i))
    (fixed : MeasurePreserving (Function.uncurry f) (p.prod μ) μ) (n : ℕ) :
    MeasurePreserving (walk f n) ((independent p).prod μ) μ := by
  let P := independent p
  induction n with
  | zero =>
    rw [show walk f 0 = Prod.snd from by funext z; simp [walk,chunk,branch]]
    exact measurePreserving_snd
  | succ n ih =>
    have pick : MeasurePreserving (fun x : Path A => x n) P p :=
      ⟨measurable_pi_apply _,Measure.infinitePi_map_eval (fun _ : ℤ => p) n⟩
    have sp : MeasurePreserving (splice n) (P.prod P) P :=
      ⟨measurable_splice _,independent_splice _ _⟩
    have left := sp.prod (MeasurePreserving.id μ)
    have right := ((MeasurePreserving.id P).prod
      (fixed.comp (pick.prod (MeasurePreserving.id μ)))).comp (measurePreserving_prodAssoc P P μ)
    have eq : walk f (n+1) ∘ Prod.map (splice n) id =
        walk f n ∘ (Prod.map id (Function.uncurry f ∘ Prod.map
          (fun x : Path A => x n) id) ∘ MeasurableEquiv.prodAssoc) := by
      funext z
      rcases z with ⟨⟨x,y⟩,a⟩
      have e : chunk n (splice n (x,y)) = chunk n x := by
        apply congrArg List.ofFn
        funext j
        have h : (j.val : ℤ) < n := by exact_mod_cast j.isLt
        simp [splice,h]
      change branch f (chunk (n+1) (splice n (x,y))) a = branch f (chunk n x) (f (y n) a)
      rw [chunk_add,chunk_one,e,last_letter]
      simp [shift,splice]
    refine ⟨walk_m mf _,?_⟩
    calc
      _ = ((P.prod P).prod μ).map (walk f (n+1) ∘ Prod.map (splice n) id) := by
        rw [← Measure.map_map (walk_m mf _) left.measurable,left.map_eq]
      _ = _ := by rw [eq]; exact (ih.comp right).map_eq

variable [MetricSpace X] [BorelSpace X]

/-- Stationary laws agree with the law of any pointwise limit of the
walks. No moment or boundedness assumption on the stationary law. -/
theorem identify (mf : ∀ i, Measurable (f i))
    (eq : μ = Measure.sum (fun i => p {i} • μ.map (f i)))
    {Y : Path A → X} (m : Measurable Y)
    (limit : ∀ x z, Tendsto (fun n => branch f (chunk n x) z) atTop (𝓝 (Y x))) :
    μ = (independent p).map Y := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  let P := independent p
  have flat (n : ℕ) :
      (∫ z, h (walk f n z) ∂P.prod μ) = ∫ x, h x ∂μ :=
    by
      rw [← integral_map_of_stronglyMeasurable (walk_m mf n) h.continuous.stronglyMeasurable,
        show (P.prod μ).map (walk f n) = μ from (walk_preserving mf (stationary mf eq) n).map_eq]
  have first : MeasurePreserving (Y ∘ Prod.fst) (P.prod μ) ((independent p).map Y) :=
    (show MeasurePreserving Y P ((independent p).map Y) from ⟨m,rfl⟩).comp measurePreserving_fst
  have lim : Tendsto (fun n => ∫ z, h (walk f n z) ∂P.prod μ) atTop
      (𝓝 (∫ z, h (Y z.1) ∂P.prod μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖h‖)
      (fun n => (h.continuous.measurable.comp (walk_m mf n)).aestronglyMeasurable)
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => h.norm_coe_le_norm _)
      (Eventually.of_forall fun z => (h.continuous.tendsto _).comp (limit z.1 z.2))
  simp only [flat] at lim
  refine (tendsto_nhds_unique tendsto_const_nhds lim).trans ?_
  exact (integral_map_of_stronglyMeasurable (μ := P.prod μ) first.measurable
    h.continuous.stronglyMeasurable).symm.trans (by rw [first.map_eq])

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open Density

variable {X Y I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : ℝ}

/-- The two bounds may refer to different centres of different measures. -/
theorem between {F G H : ℝ → ℝ} {p : ℝ} (pos : 0 < p)
    (f : Exponent F D) (h : Exponent H D) (live : ∀ r > 0, 0 < F r)
    (bounds : ∀ r > 0, p * F r ≤ G r ∧ G r ≤ H r) :
    Exponent G D := by
  have low : Exponent (fun r => p * F r) D := by
    apply Density.multiply f live (fun r hr => mul_pos pos (live r hr)) (a := p) _ pos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (mul_div_cancel_right₀ _ (live r hr).ne').symm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h low
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with r hr
    have e := bounds r hr.1
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right
      (Real.log_le_log ((mul_pos pos (live r hr.1)).trans_le e.1) e.2)
      (inv_nonpos.mpr (Real.log_neg hr.1 hr.2).le)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with r hr
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right
    (Real.log_le_log (mul_pos pos (live r hr.1)) (bounds r hr.1).1)
    (inv_nonpos.mpr (Real.log_neg hr.1 hr.2).le)

omit [IsProbabilityMeasure μ] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem push_ball {f : X → Y} (lip : LipschitzWith 1 f) (x : X) (r : ℝ) :
    μ (ball x r) ≤ μ.map f (ball (f x) r) := by
  rw [Measure.map_apply lip.continuous.measurable measurableSet_ball]
  apply measure_mono
  simpa only [NNReal.coe_one,one_mul] using (lip.mapsTo_ball one_ne_zero x r).subset_preimage

/-- A nonexpanding factor and countably many nonexpanding branches
realizing the original law suffice. Branches need not be injective,
and neither separation nor a differentiation theorem is used. -/
theorem transfer [Countable I] {b : X → Y} {c : I → Y → X} {p : I → ℝ≥0∞}
    (proj : LipschitzWith 1 b) (back : ∀ i, LipschitzWith 1 (c i))
    (live : ∀ i, 0 < p i) (fin : ∀ i, p i ≠ ∞)
    (factor : μ.map b = ν) (mix : μ = Measure.sum fun i => p i • ν.map (c i))
    (exactDim : Ball.Exact ν D) : Ball.Hausdorff μ D := by
  have typical : ∀ᵐ x ∂μ, Exponent (fun r => ν.real (ball (b x) r)) D := by
    apply ae_of_ae_map proj.continuous.measurable.aemeasurable
      (p := fun y => Exponent (fun r => ν.real (ball y r)) D)
    rw [factor]
    exact exactDim
  apply complete
  have full : ∀ᵐ x ∂μ, x ∈ μ.support ∧ Exponent (fun r => ν.real (ball (b x) r)) D :=
    (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).and typical
  refine ae_mono mix.le (show ∀ᵐ x ∂Measure.sum fun i => p i • ν.map (c i), Ball.Dyadic μ D x from ?_)
  apply Measure.ae_sum_iff.mpr
  intro i
  have small : p i • ν.map (c i) ≤ μ := by
    rw [mix]
    exact Measure.le_sum (fun j => p j • ν.map (c j)) i
  have mc := (back i).continuous.measurable
  have aux : ∀ᵐ x ∂ν.map (c i), x ∈ μ.support ∧ Exponent (fun r => ν.real (ball (b x) r)) D := by
    have z := ae_iff.mp (ae_mono small full)
    rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero] at z
    exact ae_iff.mpr (z.resolve_left (live i).ne')
  refine Measure.ae_smul_measure ?_ _
  apply (ae_map_iff mc.aemeasurable (Ball.measurable_dyadic μ D)).mpr
  filter_upwards [ae_of_ae_map mc.aemeasurable aux, show ∀ᵐ y ∂ν, y ∈ ν.support from Measure.support_mem_ae,
    show ∀ᵐ y ∂ν, Exponent (fun r => ν.real (ball y r)) D from exactDim] with y hy s d
  apply dyadic_of_exponent hy.1
  apply between (ENNReal.toReal_pos (live i).ne' (fin i)) d hy.2 (support_open s)
  intro r _
  constructor
  · rw [Measure.real,Measure.real,← ENNReal.toReal_mul]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact (mul_le_mul_of_nonneg_left (push_ball (μ := ν) (back i) y r) (zero_le (p i))).trans
      (small (ball (c i y) r))
  rw [← factor]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (push_ball proj _ _)

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts UniformMaps

variable {A X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ]
    [MeasurableSpace (List A)] [MeasurableSingletonClass (List A)]
    {f : A → X → X} {c : E → X} {b : X → E}

theorem returned (d : Blocks A) (mf : ∀ i, Measurable (f i)) (mc : Measurable c)
    (mb : Measurable b)
    (stat : μ = d.t • μ.map (c ∘ b) + Measure.sum fun i => d.p i • μ.map (f i)) :
    μ.map b = Measure.sum fun w =>
      d.law {w} • (μ.map b).map (b ∘ (branch f w ∘ c)) := by
  rw [← Measure.map_map mc mb] at stat
  have mix := expand d mf mc stat
  have eq := congrArg (Measure.map b) mix
  rw [Measure.map_sum mb.aemeasurable] at eq
  refine eq.trans ?_
  congr 1
  funext w
  rw [Measure.map_smul,Measure.map_map mb ((branch_meas mf w).comp mc),d.law_atom]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]

omit [MeasurableSpace (List A)] [MeasurableSingletonClass (List A)]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem branch_eq (g : SimInput (List A) E) (w : List (List A)) (z : E) :
    branch (fun i => ⇑(g.f i)) w z = points g.f w z := by
  induction w with
  | nil => rfl
  | cons i w ih => exact congrArg (g.f i) ih

theorem law_eq [Countable A] (d : Blocks A)
    (mf : ∀ i, Measurable (f i)) (mc : Measurable c) (mb : Measurable b)
    (stat : μ = d.t • μ.map (c ∘ b) + Measure.sum fun i => d.p i • μ.map (f i))
    (g : SimInput (List A) E) (u : Uniform g)
    (act : ∀ w y, g.f w y = b (branch f w (c y))) :
    μ.map b = (Line.independent d.law).map g.Y := by
  haveI : IsProbabilityMeasure (μ.map b) := Measure.isProbabilityMeasure_map mb.aemeasurable
  have eq : (fun w => ⇑(g.f w)) = (fun w => b ∘ (branch f w ∘ c)) :=
    funext fun w => funext (act w)
  refine identify (f := fun w => ⇑(g.f w)) ?_ ?_ (UniformMaps.measurable u) ?_
  · rw [eq]
    exact fun w => mb.comp ((branch_meas mf w).comp mc)
  · rw [eq]
    exact returned d mf mc mb stat
  intro x z
  simp_rw [branch_eq]
  exact UniformMaps.limit u x z

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [MeasurableSpace (List A)] [MeasurableSingletonClass (List A)]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem branch_lip (lf : ∀ i, LipschitzWith 1 (f i)) (w : List A) :
    LipschitzWith 1 (branch f w) := by
  induction w with
  | nil => exact LipschitzWith.id
  | cons i w ih => simpa only [one_mul] using (lf i).comp ih

/-- Apply the countable exact-overlap theorem directly to a stationary
law before the cut. Only the return maps are assumed to be similarities. -/
theorem renewal [Finite A] (d : Blocks A)
    (lf : ∀ i, LipschitzWith 1 (f i)) (lc : LipschitzWith 1 c) (lb : LipschitzWith 1 b)
    (stat : μ = d.t • μ.map (c ∘ b) + Measure.sum fun i => d.p i • μ.map (f i))
    (g : SimInput (List A) E) (u : Uniform g)
    (act : ∀ w y, g.f w y = b (branch f w (c y)))
    (loss : Integrable (fun w => -Real.log (g.r w)) d.law)
    (dim : Module.finrank ℝ E = 1) (mov : ¬ ∃ z, ∀ i, g.f i z = z) :
    ∃ h : ℝ, Tendsto (fun n : ℕ => mapEntropy (productSource d.law) g n / n) atTop (𝓝 h) ∧
      Ball.Hausdorff μ (min 1 (h / (∫ w, -Real.log (g.r w) ∂d.law))) := by
  have mf := fun i => (lf i).continuous.measurable
  have mc := lc.continuous.measurable
  have mb := lb.continuous.measurable
  have projected := law_eq d mf mc mb stat g u act
  obtain ⟨h,rate,hd⟩ := iid_line d.law g u
    (fun w => by rw [d.law_atom]; exact (d.mass_pos w).ne') d.entropy loss dim mov
  rw [← projected] at hd
  rw [← Measure.map_map mc mb] at stat
  haveI : IsProbabilityMeasure (μ.map b) := Measure.isProbabilityMeasure_map mb.aemeasurable
  refine ⟨h,rate,transfer lb ?_ d.mass_pos d.mass_fin rfl (expand d mf mc stat) hd.pointwise⟩
  intro w
  simpa only [one_mul] using (branch_lip lf w).comp lc

end CutOverlaps.History.Junction.ReturnPlane
end
