import PositiveWords
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import BarrierEstimates

/-! ### ThinAverage -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Law I) {T : I → V →L[ℝ] V}

/-- An injective letter never annihilates a nonzero product. -/
theorem time_control (inj : ∀ i, Function.Injective (T i)) {K : ℝ}
    {F : (V →L[ℝ] V) → ℝ} (h : ∀ B, B ≠ 0 → F B ≤ K)
    (n : ℕ) {B : V →L[ℝ] V} (hb : B ≠ 0) :
    (opChain p T).atTime F n B ≤ K := by
  induction n generalizing B with
  | zero => exact h _ hb
  | succ n ih =>
    rw [Chain.time_succ]
    refine (Chain.step_mono (P := opChain p T) (g := fun _ => K) ?_).trans_eq
      (Chain.step_const _ _ B)
    intro i
    apply ih
    intro he
    apply hb
    ext x
    apply inj i
    rw [ContinuousLinearMap.zero_apply,map_zero]
    exact DFunLike.congr_fun he x

theorem sum_charge [Nontrivial V] (inj : ∀ i, Function.Injective (T i))
    {N : ℕ} {v : Fin N → V} {a d : ℝ}
    (h : ∀ B : V →L[ℝ] V, B ≠ 0 → ∑ k, thin (v k) a B ≤ d) (m n : ℕ) :
    ∑ k, charge p T (thin (v k) a) m n 1 ≤ (m:ℝ)*((m+1:ℕ) * d) := by
  unfold charge
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _j ∈ range (m+1), d := by
      apply sum_le_sum
      intro j _
      rw [← time_sum (opChain p T) univ (fun k => thin (v k) a)]
      exact time_control p inj h _ one_ne_zero
    _ = _ := by simp

end Passage
end FlagRecovery.Barrier
end

/-! ### ChooseDirection -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Law I} {T : I → V →L[ℝ] V} {m : ℕ}

theorem survives_some [Nontrivial V] (inj : ∀ i, Function.Injective (T i))
    (h : Bridges p T m) {α a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    {N : ℕ} {v : Fin N → V} {d : ℝ}
    (large : (m:ℝ)*((m+1:ℕ) * d) < (N:ℝ)*(α/2))
    (count : ∀ B : V →L[ℝ] V, B ≠ 0 → ∑ k, thin (v k) a B ≤ d)
    (n : ℕ) (live : α ≤ (opChain p T).live (fun B => ‖B‖ - l) n 1) :
    ∃ j, α/2 ≤ lasts p T (v j) (a*l/(m:ℝ)) n := by
  by_contra! bad
  have avg : (∑ _ : Fin N, α/2) ≤ ∑ j, charge p T (thin (v j) a) m n 1 := by
    refine sum_le_sum (fun j _ => ?_)
    have h' := live.trans (h.compare (v j) ha hl n 1)
    rw [lasts_product,ContinuousLinearMap.one_apply] at h'
    linarith [bad j]
  have b := avg.trans (sum_charge p inj count m n)
  exact large.not_ge (by simpa using b)

/-- Incorporating a fixed prefix only costs its probability and a reduction
    of the threshold. The latter can be chosen on an open neighborhood. -/
theorem pay_prefix (p : Law I) (inj : ∀ i, Function.Injective (T i))
    {x : V} (hx : x ≠ 0) {u : ℝ} (hu : 0 < u) (w : List I) :
    ∃ r > 0, ∀ᶠ y in 𝓝 x, ∀ n : ℕ,
      p.weight w * lasts p T (prodOp T w y) u n ≤ lasts p T y r n := by
  induction w generalizing x with
  | nil =>
    exact ⟨u,hu,Eventually.of_forall fun _ _ => (one_mul _).le⟩
  | cons i w ih =>
    have ne : T i x ≠ 0 := fun h => hx (inj i (h.trans (map_zero _).symm))
    obtain ⟨r,hr,h⟩ := ih ne
    have pos := half_pos (norm_pos_iff.mpr hx)
    refine ⟨_,lt_min hr pos,?_⟩
    filter_upwards [((T i).continuous.tendsto x).eventually h,
      (continuous_norm.tendsto x).eventually (Ioi_mem_nhds
        (half_lt_self (norm_pos_iff.mpr hx)))] with y hy hy'
    intro n
    rw [Law.weight,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hy n) (p.pos i).le).trans ?_
    refine (mul_le_mul_of_nonneg_left (lasts_mono p T (min_le_left r (‖x‖/2)) _ _) (p.pos i).le).trans ?_
    exact follow_one (vectors p T) (H := fun y => ‖y‖ - min r (‖x‖/2)) n y
      (sub_pos.mpr (lt_of_le_of_lt (min_le_right _ _) hy')) i

end Passage
end FlagRecovery.Barrier
end

/-! ### NearbyDirections -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology Module

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : I → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem thin_stable {a : ℝ} {x y : V} (d : ‖x-y‖ ≤ a/2)
    (B : V →L[ℝ] V) : thin y (a/2) B ≤ thin x a B := by
  unfold thin
  split
  next h =>
    have h1 : ‖B x‖ ≤ ‖B (x-y)‖ + ‖B y‖ := by
      simpa only [map_sub,sub_add_cancel] using norm_add_le (B (x-y)) (B y)
    have h2 : ‖B (x-y)‖ ≤ ‖B‖*(a/2) :=
      (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left d (norm_nonneg _))
    rw [if_pos (show ‖B x‖ ≤ a*‖B‖ by linarith)]
  next => split <;> norm_num

theorem nearby_directions (hs : StrongAction T) {x : V} (hx : x ≠ 0) (m : ℕ) :
    ∃ (w : Fin m → List I) (a : ℝ), 0 < a ∧
    ∀ᶠ y in 𝓝 x, ∀ B : V →L[ℝ] V, B ≠ 0 →
      ∑ j, thin (prodOp T (w j) y) a B ≤ (finrank ℝ V:ℝ) := by
  obtain ⟨w,gen⟩ := general_position hs hx m
  obtain ⟨a,ha,ctrl⟩ := thick_position _ gen
  have sep (j : Fin m) :
      ∀ᶠ y in 𝓝 x, ‖prodOp T (w j) x - prodOp T (w j) y‖ < a/2 := by
    let f := prodOp T (w j)
    have ct : Continuous (fun y => ‖f x - f y‖) := (continuous_const.sub f.continuous).norm
    exact (ct.tendsto x).eventually (Iio_mem_nhds (show ‖f x - f x‖ < a/2 by simpa using half_pos ha))
  refine ⟨w,a/2,half_pos ha,?_⟩
  filter_upwards [eventually_all.mpr sep] with y hy
  intro B hb
  exact le_trans (sum_le_sum fun j _ => thin_stable (hy j).le B) (ctrl B hb)

end Passage
end FlagRecovery.Barrier
end

/-! ### AllDirections -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology Module

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {p : Law I} {T : I → V →L[ℝ] V}

/-- Positive probability of indefinite survival for the operator norm
    propagates to all unit vectors, with common constants. -/
theorem all_directions [Nontrivial V] (hs : StrongAction T)
    (inj : ∀ i, Function.Injective (T i))
    {α l : ℝ} (hα : 0 < α) (hl : 0 < l)
    (live : ∀ n, α ≤ (opChain p T).live (fun B => ‖B‖ - l) n 1) :
    ∃ r > 0, ∀ x : V, ‖x‖ = 1 → ∀ n, r ≤ lasts p T x r n := by
  obtain ⟨m,h⟩ := bridges p hs
  have hm : 0 < m := h.1
  let d : ℝ := finrank ℝ V
  obtain ⟨N,k⟩ := exists_nat_gt ((m:ℝ)*((m+1:ℕ) * d) / (α/2))
  have large := (div_lt_iff₀ (half_pos hα)).mp k
  let A := fun x (r : ℝ) => ∀ n, r ≤ lasts p T x r n
  have mono (x) {a b : ℝ} (_ : 0 < a) (hab : a ≤ b) (h : A x b) : A x a :=
    fun n => hab.trans ((h n).trans (lasts_mono p T hab n x))
  have near (x : V) (hx : ‖x‖ = 1) : ∃ r > 0, ∀ᶠ y in 𝓝 x, A y r := by
    have ne := norm_pos_iff.mp (by rw [hx]; exact one_pos : 0 < ‖x‖)
    obtain ⟨w,a,ha,spread⟩ := nearby_directions hs ne N
    have hu : 0 < a*l/(m:ℝ) := by positivity
    choose t ht hnear using fun j => pay_prefix p inj ne hu (w j)
    let c (j : Fin N) := min (t j) (p.weight (w j) * (α/2))
    have pc (j : Fin N) : 0 < c j := lt_min (ht j)
      (mul_pos (p.weight_pos _) (half_pos hα))
    have hn : (univ : Finset (Fin N)).Nonempty := by
      have pN : 0 < N := by
        unfold d at k
        exact_mod_cast ((by positivity : (0:ℝ) ≤ (m:ℝ)*((m+1:ℕ) * (finrank ℝ V : ℝ)) / (α/2)).trans_lt k)
      exact ⟨⟨0,pN⟩,mem_univ _⟩
    refine ⟨univ.inf' hn c,(lt_inf'_iff _).mpr (fun j _ => pc j),?_⟩
    filter_upwards [spread,eventually_all.mpr hnear] with y hy high
    intro n
    obtain ⟨j,hj⟩ := survives_some inj h ha hl large hy n (live n)
    have le : univ.inf' hn c ≤ c j := inf'_le c (mem_univ j)
    exact (le.trans (min_le_right _ _)).trans
      ((mul_le_mul_of_nonneg_left hj (p.weight_pos _).le).trans
        ((high j n).trans (lasts_mono p T (le.trans (min_le_left _ _)) n y)))
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  simpa only [A, Metric.mem_sphere, dist_zero_right] using
    compact_lower (isCompact_sphere (0 : V) 1) A mono
      (fun x hx => near x (by simpa using hx))

end Passage
end FlagRecovery.Barrier
end

/-! ### Downside -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I S : Type*} [Fintype I]

/-- The same positive probability of staying within B below the current
    value works at every admissible state and for every horizon. -/
structure Sustained (P : Chain S I) (H : S → ℝ) (A : S → Prop) (q B J : ℝ) : Prop where
  prob : 0 < q
  buffer : 0 < B
  bound : 0 ≤ J
  valid : ∀ s, A s → ∀ i, A (P.move s i)
  below : ∀ s, A s → ∀ i, H s - J ≤ H (P.move s i)
  stays : ∀ s, A s → ∀ n, q ≤ P.live (fun t => H t - (H s-B)) n s

def deficit (H : S → ℝ) (u : ℝ) (s : S) := max (u-H s) 0

variable {P : Chain S I} {H : S → ℝ} {A : S → Prop} {q B J : ℝ}

theorem shift_deficit {u v : ℝ} {d : ℝ} (hd : 0 ≤ d) (le : u ≤ v+d)
    (n : ℕ) (s : S) :
    P.atTime (deficit H u) n s ≤ P.atTime (deficit H v) n s + d := by
  have h (t : S) : deficit H u t ≤ deficit H v t + d := by
    unfold deficit
    exact max_le (by linarith [le_max_left (v-H t) 0])
      (add_nonneg (le_max_right _ _) hd)
  simpa only [Chain.time_add,Chain.time_const] using P.time_mono h n s

namespace Sustained

variable (h : Sustained P H A q B J)

include h

/-- The cost of a first crossing is paid only on the event of a crossing.
    This gives a uniform bound for the negative part without a drift estimate. -/
theorem downside (n : ℕ) {x : S} (hx : A x) :
    P.atTime (deficit H (H x)) n x ≤ (B+J)/q := by
  let C := (B+J)/q
  have hq := h.prob
  have hB := h.buffer
  have hJ := h.bound
  have c : 0 ≤ C := div_nonneg (by positivity) hq.le
  have key : B+(C+J)*(1-q) ≤ C := by
    have eq : C*q = B+J := div_mul_cancel₀ _ hq.ne'
    linarith [mul_nonneg hJ hq.le]
  have aux (k : ℕ) (s : S) (hs : A s) (u : ℝ) (hu : u ≤ H s+J) :
      P.atTime (deficit H u) k s ≤
        (C+J)*(1-P.live (fun t => H t - u) k s) := by
    induction k generalizing s u with
    | zero =>
      simp only [Chain.time_zero, Chain.live, deficit]
      split
      next h => rw [sub_self,mul_zero,max_eq_right (by linarith)]
      next => rw [sub_zero,mul_one]; exact max_le (by linarith) (by linarith)
    | succ k ih =>
      have active (v : ℝ) (hv : v < H s) :
          P.atTime (deficit H v) (k+1) s ≤
            (C+J)*(1-P.live (fun t => H t - v) (k+1) s) := by
        have go := P.step_mono (s := s) (f := P.atTime (deficit H v) k)
          (g := fun t => (C+J)*(1-P.live (fun z => H z-v) k t))
          (fun i => ih _ (h.valid s hs i) v (by linarith [h.below s hs i]))
        rw [Chain.step_smul,Chain.step_sub (f := fun _ => 1),Chain.step_const] at go
        simpa only [Chain.time_succ, Chain.live, if_pos (sub_pos.mpr hv)] using go
      by_cases active' : u < H s
      · exact active _ active'
      have lower := active (H s-B) (by linarith)
      have cmp := mul_le_mul_of_nonneg_left
        (sub_le_sub_left (h.stays s hs (k+1)) 1) (add_nonneg c hJ)
      have shift := shift_deficit (P := P) (H := H) (u := u)
        (v := H s-B) (add_nonneg hB.le hJ) (by linarith) (k+1) s
      simp only [Chain.live, if_neg (show ¬ 0 < H s - u by linarith),sub_zero,mul_one]
      linarith
  have first := aux n x hx (H x-B) (by linarith)
  have cmp := mul_le_mul_of_nonneg_left (sub_le_sub_left (h.stays x hx n) 1)
    (add_nonneg c hJ)
  have shift := shift_deficit (P := P) (H := H) (u := H x)
    (v := H x-B) hB.le (by linarith) n x
  change _ ≤ C
  linarith

end Sustained

end Passage
end FlagRecovery.Barrier
end

/-! ### HeightControl -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open Filter Topology

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V}

def height (x : V) := Real.log ‖x‖

theorem normalize {x : V} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have h := norm_pos_iff.mpr hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

omit [Fintype I] in
theorem preserves (inj : ∀ i, Function.Injective (T i)) (x : V) (hx : x ≠ 0)
    (i : I) : T i x ≠ 0 :=
  fun e => hx (inj i (e.trans (map_zero _).symm))

theorem scale_height {x : V} (hx : x ≠ 0) {D : V →L[ℝ] V} (h : D x ≠ 0) :
    height (D (‖x‖⁻¹ • x)) = height (D x) - height x := by
  have k := norm_pos_iff.mpr hx
  unfold height
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr k),
    Real.log_mul (inv_ne_zero k.ne') (norm_ne_zero_iff.mpr h),Real.log_inv]
  ring

theorem height_lower [FiniteDimensional ℝ V] (inj : ∀ i, Function.Injective (T i)) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ x : V, x ≠ 0 → ∀ i, height x - J ≤ height (T i x) := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  let A (x : V) (k : ℕ) := ∀ i, -(k:ℝ) < height (T i x)
  have mono (x) {n m : ℕ} (h : n ≤ m) (hn : A x n) : A x m :=
    fun i => lt_of_le_of_lt (neg_le_neg (by exact_mod_cast h)) (hn i)
  have near (x : V) (hx : x ∈ Metric.sphere (0:V) 1) :
      ∃ k, ∀ᶠ y in 𝓝 x, A y k := by
    have hn : x ≠ 0 := norm_pos_iff.mp (by rw [show ‖x‖ = 1 by simpa using hx]; exact one_pos)
    obtain ⟨k,hk⟩ := exists_nat_gt (∑ i, |height (T i x)|)
    refine ⟨k,eventually_all.mpr fun i => ?_⟩
    have ct : ContinuousAt (fun y => height (T i y)) x :=
      (T i).continuous.continuousAt.norm.log (norm_ne_zero_iff.mpr (preserves inj _ hn i))
    have hh : |height (T i x)| < (k:ℝ) :=
      lt_of_le_of_lt (single_le_sum (f := fun i => |height (T i x)|)
        (fun _ _ => abs_nonneg _) (mem_univ i)) hk
    exact ct.eventually (Ioi_mem_nhds (abs_lt.mp hh).1)
  obtain ⟨k,hk⟩ := compact_index (isCompact_sphere (0:V) 1) A mono near
  refine ⟨k,Nat.cast_nonneg _,fun x hx i => ?_⟩
  have h := hk (‖x‖⁻¹ • x) (by simpa using normalize hx) i
  rw [scale_height hx (preserves inj _ hx i)] at h
  linarith

end Passage
end FlagRecovery.Barrier
end

/-! ### UniformGrowth -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I S : Type*} [Fintype I] (P : Chain S I)

theorem time_on {A : S → Prop} (ok : ∀ s, A s → ∀ i, A (P.move s i))
    {F G : S → ℝ} (le : ∀ s, A s → F s ≤ G s)
    (n : ℕ) {s : S} (hs : A s) : P.atTime F n s ≤ P.atTime G n s := by
  induction n generalizing s with
  | zero => exact le _ hs
  | succ n ih => exact P.step_mono fun i => ih (ok _ hs i)

theorem time_then (F : S → ℝ) (n j : ℕ) (s : S) :
    P.atTime (P.atTime F j) n s = P.atTime F (n+j) s := by
  induction n generalizing s with
  | zero => rw [zero_add]; rfl
  | succ n ih => rw [Chain.time_succ,funext ih,Nat.succ_add]; rfl

theorem pot_swap (F : S → ℝ) (n j : ℕ) (s : S) :
    P.atTime (P.pot F j) n s = P.pot (P.atTime F n) j s := by
  unfold Chain.pot
  rw [time_sum P (range j) (fun k => P.atTime F k)]
  exact sum_congr rfl fun k _ => by rw [time_then, time_then, Nat.add_comm]

/-- A uniform gain of one at length b forces any uniform upper bound on
    the expected gain at length n to be at least n/b. -/
theorem positive_rate {A : S → Prop} (ok : ∀ s, A s → ∀ i, A (P.move s i))
    {H : S → ℝ} {b : ℕ} (gain : ∀ s, A s → H s + 1 ≤ P.atTime H b s)
    {n : ℕ} {M : ℝ} (bound : ∀ s, A s → P.atTime H n s ≤ H s + M)
    {x : S} (hx : A x) : (n:ℝ) ≤ (b:ℝ)*M := by
  let D := P.pot H b
  have step (s : S) (hs : A s) : D s + 1 ≤ P.step D s := by
    unfold D
    linarith [P.pot_diff H b s, gain s hs]
  have sum (k : ℕ) (s : S) (hs : A s) : D s + k ≤ P.atTime D k s := by
    induction k generalizing s with
    | zero => simp [Chain.time_zero]
    | succ k ih =>
      have h := P.step_mono (s := s) (f := fun t => D t + k)
        (g := P.atTime D k) (fun i => ih _ (ok _ hs i))
      rw [Chain.step_add,Chain.step_const] at h
      rw [Chain.time_succ,Nat.cast_succ]
      linarith [step _ hs]
  have lo := sum n x hx
  unfold D at lo
  rw [pot_swap] at lo
  have hi : P.pot (P.atTime H n) b x ≤ P.pot H b x + b*M := by
    unfold Chain.pot
    have h (k : ℕ) : P.atTime (P.atTime H n) k x ≤ P.atTime H k x + M := by
      simpa only [Chain.time_add, Chain.time_const] using time_on P ok bound k hx
    refine (sum_le_sum (s := range b) (fun i _ => h i)).trans_eq ?_
    simp [sum_add_distrib]
  linarith

end Passage
end FlagRecovery.Barrier
end

/-! ### NonpositiveRate -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Law I) (T : I → V →L[ℝ] V)

/-- The finite-word test for a nonpositive top Lyapunov exponent. It uses
    only the expected log norm of the whole operator, at finite lengths. -/
def NoGrowth : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ (opChain p T).atTime height n 1 < (n:ℝ)*ε

variable {p T}

theorem log_dominates (inj : ∀ i, Function.Injective (T i))
    (n : ℕ) {x : V} (hx : x ≠ 0) :
    (vectors p T).atTime height n x ≤ height x + (opChain p T).atTime height n 1 := by
  have eq := p.transport (fun i D => T i * D) (fun i y => T i y)
    (fun D : V →L[ℝ] V => D x) (fun B i => rfl) height n 1
  rw [ContinuousLinearMap.one_apply] at eq
  rw [← eq]
  let P := opChain p T
  have one (D : V →L[ℝ] V) (hd : D x ≠ 0) :
      height (D x) ≤ height x + height D := by
    have h := Real.log_le_log (norm_pos_iff.mpr hd) (D.le_opNorm x)
    have hD : D ≠ 0 := fun e => hd (by rw [e]; rfl)
    rw [Real.log_mul (norm_ne_zero_iff.mpr hD) (norm_ne_zero_iff.mpr hx),add_comm] at h
    exact h
  have cmp := time_on P (A := fun D => D x ≠ 0)
    (fun D hd i => preserves inj _ hd i) (F := height ∘ fun D => D x)
    (G := fun D => height x + height D) one n (s := 1) hx
  simpa only [Chain.time_add,Chain.time_const] using cmp

theorem no_positive_block [Nontrivial V] (inj : ∀ i, Function.Injective (T i))
    (slow : NoGrowth p T) (b : ℕ)
    (gain : ∀ x : V, x ≠ 0 → height x + 1 ≤ (vectors p T).atTime height b x) :
    False := by
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  obtain ⟨n,hn,rate⟩ := slow (1/((b:ℝ)+1)) (by positivity)
  have k := positive_rate (vectors p T) (A := (· ≠ 0)) (preserves inj)
    gain (n := n) (fun _ h => log_dominates inj n h) hx
  have bad := k.trans (mul_le_mul_of_nonneg_left rate.le (Nat.cast_nonneg _))
  have lt : (b:ℝ) * ((n:ℝ) * (1 / ((b:ℝ)+1))) < n := by
    rw [← mul_assoc, ← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    have : (0:ℝ) < n := by exact_mod_cast hn
    linarith
  exact lt.not_ge bad

end Passage
end FlagRecovery.Barrier
end
