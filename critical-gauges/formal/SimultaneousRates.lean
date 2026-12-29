import IteratedGains
import WordExcursions
import EuclideanVolumes

/-! ### EveryInterval -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I : Type*} {f : List I → ℝ}

theorem edge_sub (sub : ∀ u v, f (u++v) ≤ f u + f v)
    (u v : List I) : edge f (u++v) ≤ edge f u + edge f v := by
  apply (sup'_le_iff _ _).mpr
  intro w hw
  refine max_le ?_ (add_nonneg (edge_nn _ _) (edge_nn _ _))
  rcases ends_mem.mp hw with ⟨x,h⟩|⟨x,h⟩
  · rcases List.append_eq_append_iff.mp h with ⟨l,k,_⟩|⟨l,ha,hb⟩
    · exact (edge_front f ⟨l,k.symm⟩).trans (le_add_of_nonneg_right (edge_nn _ _))
    rw [ha]
    exact (sub u l).trans (add_le_add (edge_whole _ _) (edge_front _ ⟨x,hb.symm⟩))
  · rcases List.append_eq_append_iff.mp h with ⟨l,k,q⟩|⟨l,_,k⟩
    · rw [q]
      exact (sub l v).trans (add_le_add (edge_back _ ⟨x,k.symm⟩) (edge_whole _ _))
    exact (edge_back f ⟨l,k.symm⟩).trans (le_add_of_nonneg_left (edge_nn _ _))

theorem edge_empty (e : f [] = 0) : edge f [] = 0 := by
  classical
  apply le_antisymm _ (edge_nn _ _)
  apply (sup'_le_iff _ _).mpr
  intro u h
  have eq : u = [] := by simpa [ends] using h
  simp [eq,e]

def intervalError (f : List I → ℝ) (w : List I) := 2*edge (edge f) w - f w

theorem all_intervals (sub : ∀ u v, f (u++v) ≤ f u + f v)
    (u x v : List I) : |f x| ≤ intervalError f (u++x++v) := by
  let w := u++x++v
  have a : f x ≤ edge f (u++x) := edge_back _ ⟨u,rfl⟩
  have b : edge f (u++x) ≤ edge (edge f) w := edge_front _ ⟨v,rfl⟩
  have c : f u ≤ edge f w := edge_front _ ⟨x++v,(List.append_assoc _ _ _).symm⟩
  have d : f v ≤ edge f w := edge_back _ ⟨u++x,rfl⟩
  have e : f w ≤ f u + f x + f v := (sub _ _).trans (by linarith [sub u x])
  change |f x| ≤ 2*edge (edge f) w - f w
  rw [abs_le]
  constructor <;> linarith [edge_whole f w,edge_whole (edge f) w]

theorem error_nonneg (sub : ∀ u v, f (u++v) ≤ f u + f v)
    (w : List I) : 0 ≤ intervalError f w := by
  simpa using (abs_nonneg _).trans (all_intervals sub [] w [])

end Passage
end FlagRecovery.Barrier
end

/-! ### IntervalMoment -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I : Type*} [Fintype I] {p : Law I} {f : List I → ℝ}

theorem fourth_to_first {K R : ℝ} {n : ℕ} (pr : 0 < R) (f : List I → ℝ)
    (h : p.avg n (cost4 f) ≤ K*R^4) :
    p.avg n f ≤ (1+K)*R := by
  have le (w : List I) :
      R^3*f w ≤ R^4 + cost4 f w := by
    rcases le_total (f w) R with e|e
    · have nn : 0 ≤ cost4 f w := by unfold cost4;positivity
      linarith [mul_le_mul_of_nonneg_left e (pow_nonneg pr.le 3)]
    have pw := pr.le.trans e
    unfold cost4
    rw [max_eq_left pw]
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pr.le e 3) pw,
      pow_nonneg pr.le 4]
  have u := p.avg_mono (n := n) (fun w _ => le w)
  rw [Law.avg_smul,Law.avg_add,Law.avg_const] at u
  apply le_of_mul_le_mul_left _ (pow_pos pr 3)
  linarith

theorem Control.interval_moment (h : Control p f) (pos : ∀ n, 0 ≤ p.avg n f) :
    ∃ K ≥ 0, ∀ j : ℕ, p.avg (4^j) (intervalError f) ≤ K * (2:ℝ)^j := by
  obtain ⟨L,pL,b⟩ := h.fourth
  have fourth : Fourth p f L := fun j => b _
  have one := fourth.maximal pL h.nil h.sub
  have two := one.maximal (by positivity) (edge_empty h.nil) (edge_sub h.sub)
  refine ⟨2*(1+4000*(4000*L)),by positivity,fun j => ?_⟩
  have B := two (2*j)
  rw [pow_mul,show (2:ℕ)^2 = 4 by norm_num] at B
  have e : ((↑((4:ℕ)^j):ℝ))^2 = ((2:ℝ)^j)^4 := by
    push_cast
    rw [← pow_mul,← pow_mul,mul_comm _ 2,mul_comm j 4,pow_mul,pow_mul]
    norm_num
  rw [e] at B
  have small := fourth_to_first (by positivity : (0:ℝ) < 2^j) _ B
  unfold intervalError
  rw [Law.avg_sub,Law.avg_smul]
  linarith [pos (4^j)]

end Passage
end FlagRecovery.Barrier
end

/-! ### SparseIntervals -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address Filter Topology
open scoped ENNReal

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i}) {f : List I → ℝ}

theorem interval_tail (sub : ∀ u v, f (u++v) ≤ f u + f v)
    {K : ℝ} (h : ∀ j : ℕ, (law p hp).avg (4^j) (intervalError f) ≤ K * (2:ℝ)^j) (j : ℕ) :
    (iid p).real {ω | 0 < j ∧ (j:ℝ)^2 * 2^j < intervalError f (readWord ω (4^j))} ≤
      K * (1/(j:ℝ)^2) := by
  let H := fun w => 0 < j ∧ (j:ℝ)^2 * 2^j < intervalError f w
  rw [trial p hp _ H]
  rcases j.eq_zero_or_pos with rfl|pj
  · have z : indicator H = (fun _ => 0) := by funext w; simp [indicator,H]
    simp [z,Law.avg_const]
  have le (w) : (j:ℝ)^2 * 2^j * indicator H w ≤ intervalError f w := by
    unfold indicator
    split
    next hit => rw [mul_one]; exact hit.2.le
    rw [mul_zero]; exact error_nonneg sub _
  have k := ((law p hp).avg_mono (n := 4^j) (fun w _ => le w)).trans (h j)
  rw [Law.avg_smul] at k
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)^2 * 2^j by positivity)
  exact k.trans_eq (by field_simp)

theorem Control.on_blocks (h : Control (law p hp) f) (pos : ∀ n, 0 ≤ (law p hp).avg n f) :
    ∀ᵐ ω ∂iid p, ∀ᶠ j : ℕ in atTop,
      intervalError f (readWord ω (4^j)) ≤ (j:ℝ)^2 * 2^j := by
  obtain ⟨K,_,cost⟩ := h.interval_moment pos
  let S (j : ℕ) := {ω | 0 < j ∧ (j:ℝ)^2 * 2^j < intervalError f (readWord ω (4^j))}
  have sum : Summable fun j => (iid p).real (S j) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (interval_tail p hp h.sub cost)
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left _)
  have k : (∑' j, iid p (S j)) ≠ ∞ := by
    have q := ENNReal.ofReal_tsum_of_nonneg (fun j => measureReal_nonneg) sum
    simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at q
    exact q.symm.trans_ne ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem k] with ω hw
  filter_upwards [hw,eventually_gt_atTop (0:ℕ)] with j hj pj
  exact le_of_not_gt (fun bad => hj ⟨pj,bad⟩)

end Passage
end FlagRecovery.Barrier
end

/-! ### MovingWindow -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology
variable {I : Type*} {f : List I → ℝ}

theorem read_prefix (ω : ℕ → I) {n m : ℕ} (le : n ≤ m) :
    readWord ω n <+: readWord ω m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold readWord
  rw [List.ofFn_add]
  exact List.prefix_append _ _

theorem scale_four : Tendsto (fun n : ℕ => Nat.log 4 n + 1) atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop (4^j : ℕ)] with n hn
  exact (Nat.le_log_of_pow_le (by decide : 1 < 4) hn).trans (Nat.le_succ _)

theorem scale_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let j := Nat.log 4 n + 1
      (j:ℝ)^2 * 2^j < ε * n := by
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    scale_four.eventually (lim.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε/4)))]
    with n pn small
  let j := Nat.log 4 n + 1
  change (j:ℝ)^2 * (1/2)^j < ε/4 at small
  change (j:ℝ)^2 * 2^j < ε * n
  have u : (4:ℝ)^j ≤ 4*n := by
    have a : 4^j ≤ 4*n := by
      rw [show j = Nat.log 4 n + 1 from rfl,pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ pn.ne')
    exact_mod_cast a
  have e : ((1:ℝ)/2)^j * 4^j = 2^j := by rw [← mul_pow]; norm_num
  have z := mul_lt_mul_of_pos_right small (by positivity : (0:ℝ) < 4^j)
  rw [mul_assoc,e] at z
  linarith [mul_le_mul_of_nonneg_left u he.le]

theorem whole_window {ω : ℕ → I} (sub : ∀ u v, f (u++v) ≤ f u + f v)
    (cost : ∀ᶠ j : ℕ in atTop, intervalError f (readWord ω (4^j)) ≤ (j:ℝ)^2 * 2^j)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u x v, u++x++v = readWord ω n → |f x| < ε*n := by
  filter_upwards [scale_small he,scale_four.eventually cost] with n small bill u x v h
  obtain ⟨z,hz⟩ := read_prefix ω (Nat.lt_pow_succ_log_self (by decide : 1 < 4) n).le
  have q := all_intervals sub u x (v++z)
  rw [← List.append_assoc,h,hz] at q
  exact lt_of_le_of_lt (q.trans bill) small

end Passage
end FlagRecovery.Barrier
end

/-! ### LogarithmWindow -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology
variable {I : Type*} {f : List I → ℝ} {a : ℝ} {ω : ℕ → I}

/-- The error is measured on the ambient time scale n, including
    for short or adaptively selected pieces. -/
def WindowRate (ω : ℕ → I) (f : List I → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ u x v, u++x++v = readWord ω n →
    |center f a x| < ε*n

theorem WindowRate.limit (h : WindowRate ω f a) :
    Tendsto (fun n : ℕ => f (readWord ω n) / n) atTop (𝓝 a) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  refine eventually_atTop.1 ?_
  filter_upwards [h ε he,eventually_gt_atTop (0:ℕ)] with n hn pn
  have bound := hn [] _ [] (by simp : []++readWord ω n++[] = readWord ω n)
  have p : 0 < (n:ℝ) := by positivity
  rw [center,read_length] at bound
  rw [Real.dist_eq,div_sub' p.ne',abs_div,abs_of_pos p,div_lt_iff₀ p]
  exact bound

open MeasureTheory Measure Address
variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})

theorem UpperRate.realized (h : UpperRate (law p hp) f a)
    (nonneg : ∀ n, 0 ≤ (law p hp).avg n (center f a)) :
    ∀ᵐ ω ∂iid p, WindowRate ω f a := by
  have c : Control (law p hp) (center f a) := h
  filter_upwards [c.on_blocks p hp nonneg] with ω hw
  exact fun _ he => whole_window c.sub hw he

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] [FiniteDimensional ℝ V] {T : I → V →L[ℝ] V}

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem positive_error (q : Law I) (inj : ∀ i, Function.Injective (T i)) (n : ℕ) :
    0 ≤ q.avg n (center (logOp T) (exponent q T)) := by
  rw [Law.avg_center,Law.avg_logOp,sub_nonneg,mul_comm]
  rcases n.eq_zero_or_pos with rfl|pn
  · simp [logmean,Chain.time_zero,height]
  rw [← le_div_iff₀ (by positivity : (0:ℝ) < n)]
  exact csInf_le ((logmean_floor inj).mono (Set.image_subset_range _ _)) ⟨n,pn,rfl⟩

theorem logarithm_window (inj : ∀ i, Function.Injective (T i)) :
    ∀ᵐ ω ∂iid p, WindowRate ω (logOp T) (exponent (law p hp) T) :=
  (UpperRate.op _ inj).realized p hp (positive_error _ inj)

end Passage
end FlagRecovery.Barrier
end

/-! ### VolumeWindow -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address Filter Topology Module
variable {I : Type*}

theorem WindowRate.sub {ω : ℕ → I} {f g : List I → ℝ} {a b : ℝ}
    (h : WindowRate ω f a) (k : WindowRate ω g b) :
    WindowRate ω (fun x => f x - g x) (a-b) := by
  intro ε he
  filter_upwards [h _ (half_pos he),k _ (half_pos he)]
    with n hn kn u x v eq
  have d : center (fun x => f x - g x) (a-b) x = center f a x - center g b x := by
    unfold center
    ring
  rw [d]
  exact (abs_sub _ _).trans_lt (by linarith [hn _ _ _ eq,kn _ _ _ eq])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ} {A : I → E →L[ℝ] E}

theorem singular_difference (hi : ∀ i, Function.Injective (A i))
    (hr : r < finrank ℝ E) (w : List I) :
    Real.log ((cylinder A w).toLinearMap.singularValues r) =
      Real.log (singularProduct (r+1) (cylinder A w)) -
        Real.log (singularProduct r (cylinder A w)) := by
  have inj : Function.Injective (cylinder A w) := by
    rw [cylinder_reverse]
    exact prod_inj hi _
  have pos := (cylinder A w).toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp inj
  have p : 0 < singularProduct r (cylinder A w) :=
    prod_pos fun j hj => pos j ((mem_range.mp hj).trans hr)
  have e : singularProduct (r+1) (cylinder A w) = singularProduct r (cylinder A w) *
      (cylinder A w).toLinearMap.singularValues r := prod_range_succ _ _
  rw [e,Real.log_mul p.ne' (pos r hr).ne',add_sub_cancel_left]

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})

theorem volume_window (hi : ∀ i, Function.Injective (A i))
    (hr : r ≤ finrank ℝ E) :
    ∀ᵐ ω ∂iid p, WindowRate ω (fun w => Real.log (singularProduct r (cylinder A w)))
      (volumeRate (law p hp) A r) := by
  letI := form_nontrivial hr
  letI := form_finite (E := E) r
  have e : (fun w => Real.log (singularProduct r (cylinder A w))) =
      logOp (fun i => pull r (A i)) := by
    funext w
    have inj : Function.Injective (cylinder A w) := by
      rw [cylinder_reverse]
      exact prod_inj hi _
    rw [← euclidean_volume inj hr,pull_cylinder]
    rfl
  rw [e,volume_rate _ hi hr]
  exact logarithm_window p hp (fun i => pull_injective r
    ((LinearMap.injective_iff_surjective (f := (A i).toLinearMap)).mp (hi i)))

theorem singular_window (hi : ∀ i, Function.Injective (A i))
    (hr : r < finrank ℝ E) :
    ∀ᵐ ω ∂iid p, WindowRate ω
      (fun w => Real.log ((cylinder A w).toLinearMap.singularValues r))
      (volumeRate (law p hp) A (r+1) - volumeRate (law p hp) A r) := by
  filter_upwards [volume_window p hp hi hr.le,volume_window p hp hi (Nat.succ_le_of_lt hr)]
    with ω h k
  simp only [singular_difference hi hr]
  exact k.sub h

end Passage
end FlagRecovery.Barrier
end

/-! ### JointTest -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

variable {I J K : Type*} [Fintype I] {p : Law I}

theorem UpperRate.sum_terms (s : Finset J) {F : J → List I → ℝ} {a : J → ℝ}
    (h : ∀ j, UpperRate p (F j) (a j)) :
    UpperRate p (fun w => ∑ j ∈ s, F j w) (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,UpperRate]
    have e : center (fun _ : List I => (0:ℝ)) 0 = (fun _ => 0) := by
      funext w; simp [center]
    rw [e]
    exact Control.zero p
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j).add ih

theorem UpperRate.max_terms (s : Finset K) (hs : s.Nonempty)
    {F : K → List I → ℝ} {a : K → ℝ}
    (h : ∀ k, UpperRate p (F k) (a k)) :
    UpperRate p (fun w => s.sup' hs (fun k => F k w)) (s.sup' hs a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert k s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl|e
    · simpa using h k
    simp only [sup'_insert e]
    exact (h k).sup (ih e)

variable [Fintype J] [Fintype K] [Nonempty K]
    {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    [∀ j, Nontrivial (V j)] [∀ j, FiniteDimensional ℝ (V j)]
    (T : ∀ j, I → V j →L[ℝ] V j) (a : K → J → ℝ)

def jointCost (w : List I) :=
  univ.sup' univ_nonempty (fun k => ∑ j, a k j * logOp (T j) w)

def jointRate (p : Law I) :=
  univ.sup' univ_nonempty (fun k => ∑ j, a k j * exponent p (T j))

theorem joint_control (p : Law I) (inj : ∀ j i, Function.Injective (T j i))
    (pos : ∀ k j, 0 ≤ a k j) :
    UpperRate p (jointCost T a) (jointRate T a p) :=
  UpperRate.max_terms univ univ_nonempty (fun k =>
    UpperRate.sum_terms univ (fun j => (UpperRate.op p (inj j)).scale (pos k j)))

open MeasureTheory
variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem joint_excursions (q : Measure I) [IsProbabilityMeasure q]
    (hq : ∀ i, 0 < q.real {i}) (inj : ∀ j i, Function.Injective (T j i))
    (pos : ∀ k j, 0 ≤ a k j) (lo : jointRate T a (law q hq) ≤ 0) :
    Excursions q (jointCost T a) ↔ ∃ w, ∀ k, ∑ j, a k j * logOp (T j) w < 0 := by
  rw [Control.excursions_iff q hq ((joint_control T a _ inj pos).control lo)]
  simp only [jointCost,Finset.sup'_lt_iff,mem_univ,true_implies]

theorem joint_window (q : Measure I) [IsProbabilityMeasure q]
    (hq : ∀ i, 0 < q.real {i}) (inj : ∀ j i, Function.Injective (T j i))
    (pos : ∀ k j, 0 ≤ a k j) :
    ∀ᵐ ω ∂Address.iid q, WindowRate ω (jointCost T a) (jointRate T a (law q hq)) := by
  apply (joint_control T a (law q hq) inj pos).realized q hq
  intro n
  let Q := law q hq
  obtain ⟨k,hk,h⟩ := Finset.exists_mem_eq_sup' univ_nonempty
    (fun k => ∑ j, a k j * exponent Q (T j))
  let g := fun j => center (logOp (T j)) (exponent Q (T j))
  have hpos : 0 ≤ Q.avg n (fun w => ∑ j, a k j * g j w) := by
    rw [Q.avg_sum univ n (fun j w => a k j * g j w)]
    refine sum_nonneg fun j _ => ?_
    rw [Law.avg_smul]
    exact mul_nonneg (pos _ _) (positive_error _ (inj j) _)
  refine hpos.trans (Q.avg_mono fun w _ => ?_)
  have b : ∑ j, a k j * logOp (T j) w ≤ jointCost T a w :=
    le_sup' (fun x => ∑ j, a x j * logOp (T j) w) hk
  have e : jointRate T a (law q hq) = ∑ j, a k j * exponent Q (T j) := h
  rw [center,e]
  apply le_trans _ (sub_le_sub_right b _)
  simp only [g,center,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun j _ => le_of_eq (by ring)

end Passage
end FlagRecovery.Barrier
end
