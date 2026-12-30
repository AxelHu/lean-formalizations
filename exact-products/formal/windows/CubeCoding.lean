import Guessing
import HiddenTranslations
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! ### RenewalDigits -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}

abbrev Tape (q : ℕ) (ι : Type*) := ℕ → Letter q ι

instance : MeasurableSpace (Letter q ι) := ⊤

instance : MeasurableSingletonClass (Letter q ι) where
  measurableSet_singleton _ := trivial

instance [Finite ι] : Countable (Letter q ι) := by
  have inj : Function.Injective (fun a : Letter q ι ↦ (a.jump,a.digit)) := by
    rintro ⟨j,d⟩ ⟨k,e⟩ h
    simpa using h
  exact inj.countable

def level (n : ℕ) (x : Tape q ι) := ∑ j ∈ Finset.range n, ((x j).jump + 1)

def factor (q k : ℕ) : ℝ := ((q:ℝ)⁻¹)^k

def term (x : Tape q ι) (i : ι) (n : ℕ) :=
  (↑((x n).digit i).val : ℝ) * factor q (level n x)

def point (x : Tape q ι) (i : ι) := ∑' n, term x i n

lemma inverse_lt (hq : 1 < q) : (q:ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast hq)

lemma factor_pos (hq : 1 < q) (k : ℕ) : 0 < factor q k := by
  have h := lt_trans Nat.zero_lt_one hq
  unfold factor
  positivity

lemma factor_bound (hq : 1 < q) (k : ℕ) : factor q k ≤ 1 :=
  pow_le_one₀ (by positivity) (inverse_lt hq).le

lemma level_ge (n : ℕ) (x : Tape q ι) : n ≤ level n x := by
  have h : (∑ _j ∈ Finset.range n, (1:ℕ)) ≤ level n x :=
    Finset.sum_le_sum fun j _ ↦ Nat.succ_le_succ (Nat.zero_le _)
  simpa using h

lemma term_bounds (hq : 1 < q) (x : Tape q ι) (i : ι) (n : ℕ) :
    0 ≤ term x i n ∧ term x i n ≤ ((q:ℝ)-1) * ((q:ℝ)⁻¹)^n := by
  have h : ((x n).digit i).val + 1 ≤ q := ((x n).digit i).isLt
  have hd : (((x n).digit i).val:ℝ) ≤ (q:ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast h
  unfold term factor
  refine ⟨by positivity, mul_le_mul hd ?_ (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast hq.le))⟩
  exact pow_le_pow_of_le_one (by positivity) (inverse_lt hq).le (level_ge n x)

lemma series (hq : 1 < q) (x : Tape q ι) (i : ι) : Summable (term x i) :=
  Summable.of_nonneg_of_le (fun n ↦ (term_bounds hq x i n).1)
    (fun n ↦ (term_bounds hq x i n).2)
    ((summable_geometric_of_lt_one (by positivity) (inverse_lt hq)).mul_left _)

lemma in_cube (hq : 1 < q) (x : Tape q ι) (i : ι) : point x i ∈ Icc (0:ℝ) q := by
  refine ⟨tsum_nonneg fun n ↦ (term_bounds hq x i n).1,?_⟩
  have l := (series hq x i).tsum_le_tsum (fun n ↦ (term_bounds hq x i n).2)
    ((summable_geometric_of_lt_one (by positivity) (inverse_lt hq)).mul_left _)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (inverse_lt hq)] at l
  refine l.trans_eq ?_
  have qp : 1 < (q:ℝ) := by exact_mod_cast hq
  have d : 1 - (q:ℝ)⁻¹ ≠ 0 := (sub_pos.mpr (inverse_lt hq)).ne'
  have q0 : (q:ℝ) ≠ 0 := by linarith
  field_simp
  exact div_self (sub_pos.mpr qp).ne'

lemma diameter [Fintype ι] (hq : 1 < q) (x y : Tape q ι) :
    dist (point x) (point y) ≤ q := by
  refine (dist_pi_le_iff (Nat.cast_nonneg q)).mpr fun i ↦ ?_
  rw [Real.dist_eq,abs_le]
  have b := in_cube hq x i
  have d := in_cube hq y i
  constructor <;> linarith [b.1,b.2,d.1,d.2]

end Cube

end RenewalWindow
end

/-! ### RenewalCoding -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}

lemma level_step (a : Letter q ι) (x : Tape q ι) (n : ℕ) :
    level (n+1) (prepend a x) = (a.jump + 1) + level n x := by
  rw [level,Finset.sum_range_succ',add_comm]
  rfl

lemma level_put (w : Word q ι) (x : Tape q ι) (n : ℕ) :
    level (n+w.length) (put w x) = ticks w + level n x := by
  induction w with
  | nil => simp [put,ticks]
  | cons a w ih =>
    change level (n + (w.length+1)) (prepend a (put w x)) = _
    rw [← Nat.add_assoc,level_step,ih,ticks]
    simp only [Nat.add_assoc]

lemma step (hq : 1 < q) (a : Letter q ι) (x : Tape q ι) :
    point (prepend a x) = letterMap a (point x) := by
  funext i
  have l (n : ℕ) : term (prepend a x) i (n+1) = term x i n / (q:ℝ)^(a.jump+1) := by
    rw [term,level_step,term,factor,factor,pow_add,inv_pow (q:ℝ) (a.jump+1)]
    change (((x n).digit i).val:ℝ) * _ = _
    rw [div_eq_mul_inv,mul_comm ((q:ℝ)^(a.jump+1))⁻¹,mul_assoc]
  have b : term (prepend a x) i 0 = ((a.digit i).val:ℝ) := by
    simp [term,level,factor]
    rfl
  rw [point,(series hq (prepend a x) i).tsum_eq_zero_add,b]
  simp only [l,tsum_div_const]
  rfl

lemma point_put (hq : 1 < q) (w : Word q ι) (x : Tape q ι) :
    point (put w x) = origin w + factor q (ticks w) • point x := by
  have p : point (put w x) = w.foldr letterMap (point x) := by
    induction w with
    | nil => rfl
    | cons a w ih => exact (step hq a (put w x)).trans (congrArg (letterMap a) ih)
  rw [p]
  funext i
  rw [evaluate hq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,factor,inv_pow,
    div_eq_mul_inv,mul_comm ((q:ℝ)^ticks w)⁻¹]

lemma point_dist [Fintype ι] (hq : 1 < q) (w : Word q ι) (x y : Tape q ι) :
    dist (point (put w x)) (point (put w y)) =
      factor q (ticks w) * dist (point x) (point y) := by
  rw [point_put hq,point_put hq,dist_add_left,dist_smul₀,Real.norm_eq_abs,
    abs_of_pos (factor_pos hq _)]

lemma level_meas [Finite ι] (n : ℕ) : Measurable (level (q := q) (ι := ι) n) := by
  exact Finset.measurable_fun_sum _ fun j _ ↦
    (measurable_of_countable (fun a : Letter q ι ↦ a.jump+1)).comp (measurable_pi_apply j)

theorem point_meas [Finite ι] (hq : 1 < q) :
    Measurable (point (q := q) (ι := ι)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have mt (n : ℕ) : Measurable (fun x : Tape q ι ↦ term x i n) := by
    have a := measurable_of_countable (fun a : Letter q ι ↦ ((a.digit i).val:ℝ))
    exact (a.comp (measurable_pi_apply n)).mul
      ((measurable_of_countable (factor q)).comp (level_meas n))
  refine measurable_of_tendsto_metrizable
    (f := fun k x ↦ ∑ n ∈ Finset.range k, term x i n)
    (fun k ↦ Finset.measurable_fun_sum _ fun n _ ↦ mt n) ?_
  exact tendsto_pi_nhds.mpr fun x ↦ (series hq x i).hasSum.tendsto_sum_nat

end Cube

end RenewalWindow
end

/-! ### RenewalExperiment -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}
variable [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F]
  (A : (ι → ℝ) →ₗ[ℝ] F)

def experiment (hq : 1 < q) (L : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    Observation (Letter q ι) (ι → ℝ) Unit F where
  width := L
  tol := γ
  positive := hγ
  point := point
  view _ x := A (point x)
  next _ _ := ()
  scale n x := factor q (level (n * L) x)
  bound _ _ := factor_bound hq _
  step _ w _ x y e := by rw [point_put hq,point_put hq,map_add,map_add,map_smul,map_smul,e]
  ratio w hw := by
    refine ⟨factor q (ticks w),factor_pos hq _,?_,point_dist hq w⟩
    intro n x
    rw [Nat.succ_mul, show n * L + L = n * L + w.length by rw [hw], level_put,factor,pow_add]
    rfl

lemma pad (hq : 1 < q) {ε : ℝ} (he : 0 < ε) :
    ∃ d : Letter q ι, ∀ x y, dist (point (prepend d x)) (point (prepend d y)) < ε := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one hq
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos he qp) (inverse_lt hq)
  let d : Letter q ι := ⟨n,fun _ ↦ ⟨0,lt_trans zero_lt_one hq⟩⟩
  refine ⟨d,fun x y ↦ ?_⟩
  have s : factor q (ticks [d]) ≤ ((q:ℝ)⁻¹)^n := by
    change ((q:ℝ)⁻¹)^(n+1) ≤ _
    exact pow_le_pow_of_le_one (by positivity) (inverse_lt hq).le n.le_succ
  change dist (point (put [d] x)) (point (put [d] y)) < _
  rw [point_dist hq]
  exact (mul_le_mul s (diameter hq x y) dist_nonneg (by positivity)).trans_lt
    ((lt_div_iff₀ qp).mp hn)

end Cube

end RenewalWindow
end

/-! ### RenewalPadding -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}
variable [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F)

omit [Fintype ι] in
lemma add_ticks (v w : Word q ι) : ticks (v ++ w) = ticks v + ticks w := by
  induction v with
  | nil => simp [ticks]
  | cons a v ih => simp only [List.cons_append,ticks,ih,Nat.add_assoc]

theorem padded_pair (hq : 1 < q) (h : Hidden q A.ker) :
    ∃ L > (0:ℕ), ∃ γ : ℝ, ∃ g : 0 < γ, ∃ a b,
      ticks a = ticks b ∧ (experiment A hq L γ g).Pair () a b := by
  obtain ⟨v,w,len,ticks_eq,ne,mem⟩ := h
  let R := dist (origin v) (origin w)
  have r : 0 < R := dist_pos.mpr (sub_ne_zero.mp ne)
  have pos : 0 < R/4 := by positivity
  obtain ⟨d,u⟩ := pad (ι := ι) hq (half_pos r)
  refine ⟨v.length+1,Nat.succ_pos _,R/4,pos,v ++ [d],w ++ [d],by rw [add_ticks,add_ticks,ticks_eq],?_,?_,rfl,?_,?_⟩
  · simp [experiment]
  · simp [experiment,len]
  · intro x
    change A (point (put (v ++ [d]) x)) = A (point (put (w ++ [d]) x))
    rw [LinearMap.mem_ker,map_sub] at mem
    rw [put_append,put_append,point_put hq v,point_put hq w,ticks_eq,map_add,map_add,
      sub_eq_zero.mp mem]
  · intro x y
    change 2 * (R/4) < dist (point (put (v ++ [d]) x)) (point (put (w ++ [d]) y))
    rw [put_append,put_append]
    have small : dist (point (put w (put [d] y))) (point (put w (put [d] x))) < R/2 := by
      rw [point_dist hq]
      exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg (factor_bound hq _)) (u y x)
    have base : dist (point (put v (put [d] x))) (point (put w (put [d] x))) = R := by
      rw [point_put hq v,point_put hq w,ticks_eq,dist_add_right]
    have tri := dist_triangle (point (put v (put [d] x))) (point (put w (put [d] y)))
      (point (put w (put [d] x)))
    rw [base] at tri
    linarith

end Cube

end RenewalWindow
end

/-! ### RenewalGuess -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address Branch
namespace Cube

variable {q : ℕ} {ι : Type*}
variable [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F)
    {p : Measure (Letter q ι)} [IsProbabilityMeasure p]

/-- The projection is evaluated on the actual infinite series.
Any Borel function of the observation is an admissible guess. -/
theorem lattice_decay (hq : 1 < q) (h : lattice A.ker)
    (hp : ∀ i, 0 < p.real {i}) :
    ∃ L > (0:ℕ), ∃ γ > (0:ℝ), ∃ κ ∈ Ioo (0:ℝ) 1,
      ∀ n : ℕ, ∀ g : F → (ι → ℝ), Measurable (g ∘ A) →
      (iid p).real {x | dist (point x) (g (A (point x))) ≤
        γ * factor q (level (n*L) x)} ≤ κ^n := by
  obtain ⟨L,hL,γ,hγ,v,w,_,pair⟩ := padded_pair A hq ((hidden_iff hq _).mpr h)
  let O := experiment A hq L γ hγ
  let δ := min (1:ℝ) (min (weight p v) (weight p w))
  have b : δ ≤ 1 := min_le_left _ _
  have d : 0 < δ := lt_min one_pos (lt_min (weight_pos hp v) (weight_pos hp w))
  have t : O.Witnesses p δ := by
    intro s
    cases s
    exact ⟨v,w,pair,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨L,hL,γ,hγ,1-δ/2,⟨by linarith,sub_lt_self _ (half_pos d)⟩,?_⟩
  intro n g m
  have u := point_meas (ι := ι) hq
  have v' := m.comp u
  exact O.guess p hp b t () n g (measurableSet_le (u.dist v')
    (measurable_const.mul ((measurable_of_countable (factor q)).comp (level_meas (n*L)))))

theorem graph_null (hq : 1 < q) (h : lattice A.ker) (hp : ∀ i, 0 < p.real {i})
    (g : F → (ι → ℝ)) (mg : Measurable (g ∘ A)) :
    iid p {x | point x = g (A (point x))} = 0 := by
  obtain ⟨L,_,γ,hγ,κ,b,l⟩ := lattice_decay A hq h hp
  have u (n : ℕ) : (iid p).real {x | point x = g (A (point x))} ≤ κ^n := by
    apply le_trans _ (l n g mg)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x e
    change dist (point x) (g (A (point x))) ≤ γ * factor q (level (n*L) x)
    rw [dist_eq_zero.mpr e]
    exact mul_nonneg hγ.le (factor_pos hq _).le
  have z := le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one b.1.le b.2) (Eventually.of_forall u)
  exact not_ne_iff.mp fun h ↦
    (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr h (le_antisymm z measureReal_nonneg)

end Cube

end RenewalWindow
end
