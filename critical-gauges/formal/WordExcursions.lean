import IteratedGains
import IntegralCarrier
import FirstHits
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! ### InitialWords -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address Filter Topology
open scoped ENNReal

variable {I : Type*}

def readWord (ω : ℕ → I) (n : ℕ) := List.ofFn fun j : Fin n => ω j

theorem read_length (ω : ℕ → I) (n : ℕ) : (readWord ω n).length = n :=
  List.length_ofFn

theorem read_prepend (ω : ℕ → I) (i : I) (n : ℕ) :
    readWord (prepend i ω) (n+1) = i :: readWord ω n := by
  rw [readWord,List.ofFn_succ]
  rfl

def safe (H : List I → ℝ) (w : List I) (n : ℕ) :=
  {ω : ℕ → I | ∀ j : ℕ, j ≤ n → 0 < H (w ++ readWord ω j)}

theorem safe_zero {H : List I → ℝ} {w : List I} (h : 0 < H w) :
    safe H w 0 = Set.univ := by ext; simp [safe,readWord,h]

theorem safe_empty {H : List I → ℝ} {w : List I} (h : ¬ 0 < H w) (n : ℕ) :
    safe H w n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ω hω
  exact h (by simpa [readWord] using hω 0 (Nat.zero_le n))

theorem next_safe {H : List I → ℝ} {w : List I} (h : 0 < H w) (n : ℕ) (i : I) :
    prepend i ⁻¹' safe H w (n+1) = safe H (addLetter i w) n := by
  ext ω
  constructor
  · intro ok j le
    have a := ok (j+1) (Nat.succ_le_succ le)
    simpa [read_prepend,addLetter] using a
  · rintro ok (_|j) le
    · simpa [readWord] using h
    simpa [read_prepend,addLetter] using ok j (Nat.le_of_succ_le_succ le)

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem measurable_safe (H : List I → ℝ) (w : List I) (n : ℕ) :
    MeasurableSet (safe H w n) := by
  simp only [safe,Set.setOf_forall]
  refine MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => ?_))
  let S := {u : Fin j → I | 0 < H (w ++ List.ofFn u)}
  have m : Measurable (fun ω : ℕ → I => fun l : Fin j => ω l) :=
    measurable_pi_iff.mpr (fun l => measurable_pi_apply l.val)
  exact m (Set.toFinite S).measurableSet

end Passage
end FlagRecovery.Barrier
end

/-! ### RealizedExit -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address Filter Topology
open scoped ENNReal

variable {I : Type*}

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i}) {f : List I → ℝ}

theorem split_safe (H : List I → ℝ) (w : List I) (n : ℕ) (h : 0 < H w) :
    (iid p).real (safe H w (n+1)) =
      ∑ i, p.real {i} * (iid p).real (safe H (addLetter i w) n) := by
  have k := invariant p id prepend measurable_id (fun i =>
    measurable_prepend.comp ((measurable_const (a := i)).prodMk measurable_id))
    (fun _ _ => rfl) (safe H w (n+1)) (measurable_safe _ _ _)
  simpa only [Measure.map_id,next_safe h] using k

theorem live_mass (H : List I → ℝ) (w : List I) (n : ℕ) :
    (iid p).real (safe H w n) = (history (law p hp)).live H n w := by
  induction n generalizing w with
  | zero =>
    by_cases h : 0 < H w
    · simp [safe_zero h,Chain.live,h]
    simp [safe_empty h,Chain.live,h]
  | succ n ih =>
    by_cases h : 0 < H w
    · rw [split_safe p _ _ _ h]
      simp only [Chain.live,if_pos h]
      exact sum_congr rfl (fun i _ => congrArg (p.real {i} * ·) (ih (addLetter i w)))
    simp [safe_empty h,Chain.live,h]

theorem almost_hits (H : List I → ℝ) (hit : ∀ ε : ℝ, 0 < ε →
    ∃ n, (history (law p hp)).live H n [] < ε) :
    ∀ᵐ ω ∂iid p, ∃ n, H (readWord ω n) ≤ 0 := by
  rw [ae_iff]
  let bad := {ω : ℕ → I | ¬ ∃ n, H (readWord ω n) ≤ 0}
  have sub (n : ℕ) : bad ⊆ safe H [] n := by
    intro ω h j _
    exact lt_of_not_ge (fun k => h ⟨j,k⟩)
  have k : (iid p).real bad = 0 := by
    by_contra nz
    obtain ⟨n,hn⟩ := hit _ (lt_of_le_of_ne measureReal_nonneg (Ne.symm nz))
    rw [← live_mass] at hn
    exact hn.not_ge (measureReal_mono (sub n))
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp k

end Passage
end FlagRecovery.Barrier
end

/-! ### OneSidedLaw -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address Filter Topology
open scoped ENNReal

variable {I : Type*}

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i}) {f : List I → ℝ}

/-- The same positive c works almost surely at arbitrarily late times,
    with an arbitrary additional saving. -/
def Excursions (p : Measure I) (f : List I → ℝ) :=
  ∃ c > 0, ∀ᵐ ω ∂iid p, ∀ A : ℝ, ∀ m : ℕ, ∃ n ≥ m,
    f (readWord ω n) + c * wave n ≤ -A

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem late_values (F : ℕ → ℝ) (h : ∀ j : ℕ, ∃ n, F n ≤ -(j:ℝ)) (A : ℝ) (m : ℕ) :
    ∃ n ≥ m, F n ≤ -A := by
  let B := ∑ j ∈ range m, |F j|
  obtain ⟨j,hj⟩ := exists_nat_gt (max A B)
  obtain ⟨n,hn⟩ := h j
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hj
  refine ⟨n,?_,by linarith⟩
  by_contra! bad
  have v : |F n| ≤ B := single_le_sum (f := fun j => |F j|)
    (fun _ _ => abs_nonneg _) (mem_range.mpr bad)
  linarith [neg_le_abs (F n)]

theorem Deep.realized (h : Deep (law p hp) f) : Excursions p f := by
  obtain ⟨c,pc,hit⟩ := h
  have one (j : ℕ) := almost_hits p hp (barrier f c j) (hit j)
  refine ⟨c,pc,?_⟩
  filter_upwards [ae_all_iff.mpr one] with ω hw
  apply late_values
  intro j
  obtain ⟨n,hn⟩ := hw j
  rw [barrier,read_length] at hn
  exact ⟨n,by linarith⟩

omit [Fintype I] [MeasurableSingletonClass I] in
theorem Excursions.negative (h : Excursions p f) : ∃ w, f w < 0 := by
  obtain ⟨c,pc,ae⟩ := h
  obtain ⟨ω,hω⟩ := ae.exists
  obtain ⟨n,_,lo⟩ := hω 1 0
  exact ⟨readWord ω n,by linarith [mul_nonneg pc.le (wave_nonneg n)]⟩

theorem Control.excursions_iff (h : Control (law p hp) f) :
    Excursions p f ↔ ∃ w, f w < 0 :=
  ⟨Excursions.negative p,fun neg => Deep.realized p hp (h.deep neg)⟩

theorem op_excursions {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] [FiniteDimensional ℝ V] {T : I → V →L[ℝ] V}
    (inj : ∀ i, Function.Injective (T i)) (lo : exponent (law p hp) T ≤ 0) :
    Excursions p (logOp T) ↔ ∃ w, ‖prodOp T w‖ < 1 := by
  rw [Control.excursions_iff p hp ((UpperRate.op _ inj).control lo)]
  apply exists_congr
  intro w
  rw [logOp,height,Real.log_neg_iff (norm_pos_iff.mpr (inj_nonzero (prod_inj inj w)))]

end Passage
end FlagRecovery.Barrier
end

/-! ### FiniteTrials -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address Filter Topology
open scoped ENNReal

variable {I : Type*}

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i}) {f : List I → ℝ}

open scoped Classical in
def indicator (H : List I → Prop) (w : List I) : ℝ := if H w then 1 else 0

theorem measurable_read (n : ℕ) (H : List I → Prop) :
    MeasurableSet {ω : ℕ → I | H (readWord ω n)} := by
  let S := {u : Fin n → I | H (List.ofFn u)}
  have m : Measurable (fun ω : ℕ → I => fun l : Fin n => ω l) :=
    measurable_pi_iff.mpr (fun l => measurable_pi_apply l.val)
  exact m (Set.toFinite S).measurableSet

theorem trial (n : ℕ) (H : List I → Prop) :
    (iid p).real {ω | H (readWord ω n)} = (law p hp).avg n (indicator H) := by
  classical
  induction n generalizing H with
  | zero =>
    rw [Law.avg_zero]
    by_cases h : H [] <;> simp [readWord,h,indicator]
  | succ n ih =>
    have k := invariant p id prepend measurable_id (fun i =>
      measurable_prepend.comp ((measurable_const (a := i)).prodMk measurable_id)) (fun _ _ => rfl)
      _ (measurable_read (n+1) H)
    rw [Measure.map_id] at k
    rw [k,Law.avg_cons]
    refine sum_congr rfl (fun i _ => congrArg (p.real {i} * ·) ?_)
    have eq : prepend i ⁻¹' {ω : ℕ → I | H (readWord ω (n+1))} =
        {ω | H (i::readWord ω n)} := by ext; simp [read_prepend]
    rw [eq]
    exact ih (fun w => H (i::w))

end Passage
end FlagRecovery.Barrier
end

/-! ### ReverseWords -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {p : Law I} {A : I → E →L[ℝ] E}

theorem Law.avg_reverse (p : Law I) (n : ℕ) (F : List I → ℝ) :
    p.avg n (fun w => F w.reverse) = p.avg n F := by
  induction n generalizing F with
  | zero => simp [avg_zero]
  | succ n ih =>
    rw [avg_cons,avg_append]
    have single (u : List I) : p.avg 1 (fun v => F (u++v)) = ∑ i, p.p i * F (u++[i]) := by
      rw [avg_cons]
      simp only [avg_zero]
    simp only [single]
    rw [p.avg_sum univ n (fun i u => p.p i * F (u++[i]))]
    refine sum_congr rfl (fun i _ => ?_)
    rw [p.avg_smul]
    simp only [List.reverse_cons]
    exact congrArg (p.p i * ·) (ih (fun u => F (u++[i])))

omit [Fintype I] in
theorem cylinder_reverse (A : I → E →L[ℝ] E) (w : List I) :
    cylinder A w = prodOp A w.reverse := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons,snoc,← ih]
    simp [cylinder]

theorem UpperRate.cylinder_fourth [Nontrivial E] [FiniteDimensional ℝ E]
    (p : Law I) (inj : ∀ i, Function.Injective (A i)) :
    ∃ K ≥ 0, ∀ n, p.avg n (cost4 (center (fun w => height (cylinder A w)) (exponent p A))) ≤
      K * (n:ℝ)^2 := by
  obtain ⟨K,hk,upper⟩ := Control.fourth (UpperRate.op p inj)
  refine ⟨K,hk,fun n => ?_⟩
  rw [← Law.avg_reverse]
  simpa only [cost4,center,List.length_reverse,cylinder_reverse,List.reverse_reverse,logOp]
    using upper n

end Passage
end FlagRecovery.Barrier
end

/-! ### FourthTail -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address Filter Topology
open scoped ENNReal

variable {I : Type*}

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i}) {f : List I → ℝ}

theorem fourth_tail {K β : ℝ} (upper : ∀ n, (law p hp).avg n (cost4 f) ≤ K*(n:ℝ)^2)
    (pb : 0 < β) (n : ℕ) :
    (iid p).real {ω | 0 < n ∧ β*n < f (readWord ω n)} ≤
      (K/β^4) * (1/(n:ℝ)^2) := by
  let H := fun w => 0 < n ∧ β*n < f w
  rw [trial p hp n H]
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [Law.avg_zero,indicator,H]
  have pn : 0 < (n:ℝ) := by positivity
  have le (w : List I) : (β*n)^4 * indicator H w ≤ cost4 f w := by
    unfold indicator
    split
    next hit =>
      rw [mul_one]
      exact pow_le_pow_left₀ (mul_pos pb pn).le (hit.2.le.trans (le_max_left _ _)) _
    rw [mul_zero]
    unfold cost4
    positivity
  have k := ((law p hp).avg_mono (n := n) (fun w _ => le w)).trans (upper n)
  rw [Law.avg_smul] at k
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos pb pn) 4)
  exact k.trans_eq (by field_simp)

theorem eventual_upper {K β : ℝ} (upper : ∀ n, (law p hp).avg n (cost4 f) ≤ K*(n:ℝ)^2)
    (pb : 0 < β) :
    ∀ᵐ ω ∂iid p, ∀ᶠ n in atTop, f (readWord ω n) ≤ β*n := by
  let S (n : ℕ) := {ω | 0 < n ∧ β*n < f (readWord ω n)}
  have sum : Summable fun n => (iid p).real (S n) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fourth_tail p hp upper pb)
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left _)
  have k : (∑' n, iid p (S n)) ≠ ∞ := by
    have q := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) sum
    simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at q
    exact q.symm.trans_ne ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem k] with ω hw
  filter_upwards [hw,eventually_gt_atTop (0:ℕ)] with n hn pn
  exact le_of_not_gt (fun bad => hn ⟨pn,bad⟩)

end Passage
end FlagRecovery.Barrier
end

/-! ### CylinderDecay -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address Filter Topology
open scoped ENNReal

variable {I : Type*}

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i}) {f : List I → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : I → E →L[ℝ] E} (b : I → E)

/-- From the finite-block infimum to eventual decay in cylinder order. -/
theorem decaying_cylinders [Nontrivial E] (inj : ∀ i, Function.Injective (A i))
    (negative : exponent (law p hp) A < 0) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ᵐ ω ∂iid p, ∀ᶠ n in atTop, ‖cylinder A (readWord ω n)‖ ≤ a^n := by
  let rate := exponent (law p hp) A
  have lo : rate < 0 := negative
  obtain ⟨K,_,hK⟩ := UpperRate.cylinder_fourth (law p hp) inj
  have pb : 0 < -rate/2 := by linarith
  refine ⟨Real.exp (rate/2),Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith),?_⟩
  filter_upwards [eventual_upper p hp hK pb] with ω hω
  filter_upwards [hω] with n hn
  have pn : 0 < ‖cylinder A (readWord ω n)‖ := by
    rw [cylinder_reverse]
    exact norm_pos_iff.mpr (inj_nonzero (prod_inj inj _))
  change center _ rate _ ≤ _ at hn
  rw [center,read_length,height] at hn
  rw [← Real.exp_nat_mul,← Real.log_le_iff_le_exp pn]
  linarith

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [FiniteDimensional ℝ E] in
theorem cylinder_increment (n : ℕ) (ω : ℕ → I) :
    partialPoint (affine (fun i => (A i).toLinearMap) b) (n+1) ω -
      partialPoint (affine (fun i => (A i).toLinearMap) b) n ω =
        cylinder A (readWord ω n) (b (ω n)) := by
  induction n generalizing ω with
  | zero => simp [partialPoint,affine,readWord,cylinder]
  | succ n ih =>
    let τ := fun j => ω (j+1)
    have e : readWord ω (n+1) = ω 0 :: readWord τ n := by
      rw [readWord,List.ofFn_succ]
      rfl
    let F := partialPoint (affine (fun i => (A i).toLinearMap) b)
    change (A (ω 0) (F (n+1) τ) + b (ω 0)) - (A (ω 0) (F n τ) + b (ω 0)) = _
    rw [add_sub_add_right_eq_sub,← map_sub]
    have q : F (n+1) τ - F n τ = cylinder A (readWord τ n) (b (ω (n+1))) := ih τ
    rw [q,e]
    simp [cylinder]

end Passage
end FlagRecovery.Barrier
end
