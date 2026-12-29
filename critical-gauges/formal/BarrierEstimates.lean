import PassageFoundations
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! ### BarrierPotential -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I)

/-- Summing b consecutive iterates turns a b-step drift into a one-step drift. -/
def pot (f : S → ℝ) (b : ℕ) (s : S) := ∑ k ∈ range b, P.atTime f k s

theorem pot_diff (f : S → ℝ) (b : ℕ) (s : S) :
    P.step (P.pot f b) s - P.pot f b s = P.atTime f b s - f s := by
  unfold pot
  rw [step_sum (f := fun k => P.atTime f k), ← sum_sub_distrib]
  exact sum_range_sub (fun k => P.atTime f k s) b

/-- A potential bounded above up to the first overshoot controls accumulated costs.
    Neither the start nor the killing time is restricted to a block boundary. -/
theorem killed_bound (H f V : S → ℝ) (B : ℝ) (valid : S → Prop)
    (upper : ∀ s, valid s → V s ≤ B)
    (move_valid : ∀ s, 0 < H s → ∀ i, valid (P.move s i))
    (drift : ∀ s, 0 < H s → f s ≤ P.step V s - V s)
    (n : ℕ) (s : S) (hs : valid s) :
    P.killed H f n s ≤ B - V s := by
  induction n generalizing s with
  | zero => exact sub_nonneg.mpr (upper s hs)
  | succ n ih =>
    simp only [killed]
    split
    next h =>
      have h1 := P.step_mono (f := P.killed H f n) (g := fun t => B - V t)
        (s := s) fun i => ih _ (move_valid s h i)
      rw [P.step_sub (fun _ => B), P.step_const] at h1
      linarith [drift s h]
    next => exact sub_nonneg.mpr (upper s hs)

end Chain

end FlagRecovery.Barrier
end

/-! ### BlockVariance -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

def price (b : ℕ) (J v : ℝ) := (4 * (1 + (b : ℝ) * J))⁻¹ * v

def margin (b : ℕ) (D J : ℝ) := D + ((b : ℝ) + 1) * J

def ceiling (b : ℕ) (D J θ : ℝ) := (b : ℝ) * Real.exp (θ * margin b D J)

def dec (M : S → ℝ) (θ : ℝ) (s : S) := Real.exp (-θ * M s)

theorem pot_nonneg (P : Chain S I) (M : S → ℝ) (θ : ℝ) (b : ℕ) (s : S) :
    0 ≤ P.pot (dec M θ) b s := by
  apply sum_nonneg
  intro n hn
  clear hn
  induction n generalizing s with
  | zero => exact (Real.exp_pos _).le
  | succ n ih =>
    exact sum_nonneg fun i _ => mul_nonneg (P.nonneg _ _) (ih _)

include w

theorem above (s : S) (hs : 0 < H s) : -D ≤ M s := by
  linarith [(abs_le.mp (w.correct s)).1]

theorem upper_potential {θ : ℝ} (hθ : 0 ≤ θ)
    (b : ℕ) (s : S) (hs : -(D+J) ≤ M s) :
    P.pot (dec M θ) b s ≤ ceiling b D J θ := by
  let L := margin b D J
  calc
    _ ≤ ∑ _k ∈ range b, Real.exp (θ * L) := by
      apply sum_le_sum
      intro k hk
      rw [← P.time_const (Real.exp (θ * L)) k s]
      refine w.time_band s k (fun t ht => Real.exp_le_exp.mpr ?_)
      have hk' : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast (mem_range.mp hk).le
      have hJ := w.J0
      have lower : -M t ≤ L := by
        unfold L margin
        linarith [(abs_le.mp ht).1, mul_le_mul_of_nonneg_right hk' hJ]
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left lower hθ
    _ = ceiling b D J θ := by simp [ceiling, L]

theorem corrected_bound {b : ℕ} {v θ : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (n : ℕ) (s : S) (hs : 0 < H s) :
    price b J v * θ^2 * P.killed H (dec M θ) n s ≤
      ceiling b D J θ - P.pot (dec M θ) b s := by
  let V := P.pot (dec M θ) b
  let c := price b J v * θ^2
  have step_ok : ∀ t, 0 < H t → ∀ i, -(D+J) ≤ M (P.move t i) := by
    intro t ht i
    linarith [(abs_le.mp (w.jump t i)).1, w.above t ht]
  have gain : ∀ t, 0 < H t → c * dec M θ t ≤ P.step V t - V t := by
    intro t _
    unfold V
    rw [P.pot_diff]
    have hd := w.block_drift (var t) hθ hθ'
    unfold c price dec
    linarith
  have valid : -(D+J) ≤ M s := by linarith [w.above s hs, w.J0]
  have h := P.killed_bound H (fun t => c * dec M θ t) V (ceiling b D J θ)
    (fun t => -(D+J) ≤ M t) (w.upper_potential hθ b)
    step_ok gain n s valid
  rw [P.killed_smul] at h
  exact h

end Walk

end FlagRecovery.Barrier
end

/-! ### StartingHeight -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

theorem exp_line (θ a x : ℝ) :
    Real.exp (θ*a) * (1 - θ*(x+a)) ≤ Real.exp (-θ*x) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-θ*(x+a)))
    (Real.exp_pos (θ*a)).le
  rw [← Real.exp_add, show θ*a + -θ*(x+a) = -θ*x by ring] at h
  linarith

include w

theorem start_cap (b : ℕ) (θ : ℝ) (s : S) :
    ceiling b D J θ - P.pot (dec M θ) b s ≤
      ceiling b D J θ * θ * (M s + margin b D J) := by
  let a := margin b D J
  have h : ∑ _k ∈ range b, Real.exp (θ*a) * (1 - θ*(M s+a)) ≤
      P.pot (dec M θ) b s := by
    apply sum_le_sum
    intro k _
    have e := w.time_band
      (f := fun t => Real.exp (θ*a) * (1 - θ*(M t+a)))
      (g := dec M θ) s k (fun t _ => exp_line θ a (M t))
    simp only [P.time_smul, P.time_sub, P.time_add, P.time_const, w.centre] at e
    exact e
  simp only [sum_const, card_range, nsmul_eq_mul, a] at h
  unfold ceiling
  linarith

theorem valid_start (s : S) (hs : 0 < H s) : -(D+J) ≤ M s := by
  linarith [w.above s hs, w.J0]

theorem valid_next (s : S) (hs : 0 < H s) (i : I) : -(D+J) ≤ M (P.move s i) := by
  linarith [w.above s hs, (abs_le.mp (w.jump s i)).1]

theorem start_nonneg (b : ℕ) (s : S) (hs : -(D+J) ≤ M s) :
    0 ≤ M s + margin b D J := by
  unfold margin
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) w.J0]

theorem scaled_occupation {b : ℕ} {v θ : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (n : ℕ) (s : S) (hs : 0 < H s) :
    price b J v * θ^2 * P.killed H (dec M θ) n s ≤
      ceiling b D J θ * min 1 (θ * (M s + margin b D J)) := by
  apply (w.corrected_bound var hθ hθ' n s hs).trans
  rw [mul_min_of_nonneg _ _ (show 0 ≤ ceiling b D J θ by unfold ceiling; positivity),
    mul_one, ← mul_assoc]
  exact le_min (sub_le_self _ (pot_nonneg _ _ _ _ _)) (w.start_cap _ _ _)

end Walk
end FlagRecovery.Barrier
end

/-! ### Occupation -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

def budget (b : ℕ) (D J v : ℝ) : ℝ :=
  Real.exp D * ceiling b D J 1 / price b J v

theorem price_pos (b : ℕ) {J v : ℝ} (hJ : 0 ≤ J) (hv : 0 < v) :
    0 < price b J v := by
  unfold price
  positivity

include w

theorem actual_cost {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (s : S) :
    dec H θ s ≤ Real.exp D * dec M θ s := by
  unfold dec
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (w.correct s)).2 hθ
  linarith [mul_le_mul_of_nonneg_right hθ' w.D0]

/-- Uniform in the initial positive height and in the horizon.
    The power of θ is tracked and remains valid for arbitrarily small θ. -/
theorem occupation {b : ℕ} {v θ : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hv : 0 < v) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (n : ℕ) (s : S) (hs : 0 < H s) :
    θ^2 * P.killed H (dec H θ) n s ≤ budget b D J v := by
  have comp := P.killed_mono H (g := fun t => Real.exp D * dec M θ t)
    (fun t _ => w.actual_cost hθ.le hθ' t) n s
  rw [P.killed_smul] at comp
  have pm := price_pos b w.J0 hv
  have cap : ceiling b D J θ ≤ ceiling b D J 1 := by
    have hJ := w.J0
    have hD := w.D0
    unfold ceiling
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hθ' (by unfold margin; positivity))
  have c := (w.corrected_bound var hθ.le hθ' n s hs).trans
    ((sub_le_self _ (pot_nonneg _ _ _ _ _)).trans cap)
  unfold budget
  rw [le_div_iff₀ pm]
  calc
    _ ≤ θ^2 * (Real.exp D * P.killed H (dec M θ) n s) * price b J v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left comp (sq_nonneg _)) pm.le
    _ = Real.exp D * (price b J v * θ^2 * P.killed H (dec M θ) n s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left c (Real.exp_pos D).le

/-- Expected number of visits at height at most j+1 before killing. -/
theorem visit_interval {b : ℕ} {v j : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hv : 0 < v) (hj : 0 ≤ j)
    (n : ℕ) (s : S) (hs : 0 < H s) :
    P.killed H (fun t => if H t ≤ j + 1 then 1 else 0) n s ≤
      Real.exp 1 * budget b D J v * (j+1)^2 := by
  let θ := (j+1)⁻¹
  have ha : 0 < j+1 := by linarith
  have hp : 0 < θ := inv_pos.mpr ha
  have hu : θ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have cost (t : S) (_ : 0 < H t) :
      (if H t ≤ j+1 then 1 else 0) ≤ Real.exp 1 * dec H θ t := by
    unfold dec
    rw [← Real.exp_add]
    split
    next ht =>
      apply Real.one_le_exp_iff.mpr
      have h1 := mul_le_mul_of_nonneg_left ht hp.le
      rw [show θ * (j+1) = 1 from inv_mul_cancel₀ ha.ne'] at h1
      linarith
    next => exact (Real.exp_pos _).le
  have comp := P.killed_mono H cost n s
  rw [P.killed_smul] at comp
  have bound := w.occupation var hv hp hu n s hs
  unfold θ at bound
  rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at bound
  rw [mul_assoc]
  exact comp.trans (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le)

end Walk

end FlagRecovery.Barrier
end

/-! ### SurvivalEstimate -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

include w

theorem survival_potential {b : ℕ} {v θ : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hv : 0 < v) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (n : ℕ) (s : S) (hs : 0 < H s) :
    (n : ℝ) * (price b J v * θ^2) * P.live H n s ≤
      ((b : ℝ) + (n : ℝ) * (price b J v * θ^2)) * θ * (M s + margin b D J) := by
  let a := margin b D J
  let r := Real.exp (θ*a)
  let V := P.pot (dec M θ) b
  let e := price b J v * θ^2
  let W := fun t => ceiling b D J θ - V t
  let K := fun t => M t + a
  have hr : 0 < r := Real.exp_pos _
  have he : 0 ≤ e := mul_nonneg (price_pos b w.J0 hv).le (sq_nonneg _)
  have mart (t : S) (_ : 0 < H t) : P.step K t = K t := by
    unfold K
    rw [P.step_add, P.step_const, w.centred]
  have drift (t : S) (_ : 0 < H t) : P.step W t + e*r ≤ W t + e*r*θ*K t := by
    have lb : e * dec M θ t ≤ P.step V t - V t := by
      unfold V
      rw [P.pot_diff]
      have hd := w.block_drift (var t) hθ hθ'
      unfold e price dec
      linarith
    have low : r * (1 - θ * K t) ≤ dec M θ t := exp_line _ _ _
    unfold W
    rw [P.step_sub, P.step_const]
    linarith [mul_le_mul_of_nonneg_left low he]
  have h := P.live_potential H W K (fun t => -(D+J) ≤ M t)
    (mul_nonneg he hr.le) hθ (fun t ht => sub_nonneg.mpr (w.upper_potential hθ b t ht))
    (w.start_nonneg b) w.valid_next mart drift n s (w.valid_start s hs)
  have upper : W s ≤ (b : ℝ) * r * θ * K s := w.start_cap _ _ _
  change (n : ℝ) * e * P.live H n s ≤ ((b : ℝ) + (n : ℝ)*e) * θ * K s
  apply le_of_mul_le_mul_left _ hr
  linarith

theorem survival {b : ℕ} {v : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hv : 0 < v) (n : ℕ) (hn : 0 < n) (s : S) (hs : 0 < H s) :
    P.live H n s ≤ (1 + (b : ℝ) / price b J v) *
      (M s + margin b D J) / Real.sqrt (n : ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 1 ≤ Real.sqrt (n : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_of_lt hn)
  have h := w.survival_potential var hv (by positivity : 0 ≤ (Real.sqrt (n : ℝ))⁻¹)
    (inv_le_one_of_one_le₀ hl) n s hs
  have hp := price_pos b w.J0 hv
  rw [inv_pow, Real.sq_sqrt hn'.le, mul_left_comm (n:ℝ), mul_inv_cancel₀ hn'.ne',
    mul_one] at h
  have hr : 0 < Real.sqrt (n : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  exact h.trans_eq (by field_simp; ring)

end Walk
end FlagRecovery.Barrier
end

/-! ### PrefixCover -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory

variable {S I X : Type*} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]

/-- A measure family following the same branches as the height chain.
    The expansion hypothesis is needed only on compact sets. -/
structure Images (P : Chain S I) (H : S → ℝ) (μ : S → Measure X)
    (ν : Measure X) where
  act : S → I → X → X
  cont : ∀ s i, Continuous (act s i)
  push : ∀ s E, MeasurableSet E →
    (μ s).real E = ∑ i, P.p s i * (μ (P.move s i)).real (act s i ⁻¹' E)
  expand : ∀ s i K, IsCompact K →
    ν.real (act s i '' K) ≤
      (P.p s i * Real.exp (H (P.move s i) - H s)) * ν.real K

namespace Images

variable {P : Chain S I} {H : S → ℝ} {μ : S → Measure X} {ν : Measure X}
    (T : Images P H μ ν)

def cover (K : Set X) : ℕ → S → Set X
  | 0 => fun s => if 0 < H s then ∅ else K
  | n+1 => fun s => if 0 < H s then
      ⋃ i, T.act s i '' (cover K n (P.move s i)) else K

theorem compact {K : Set X} (hK : IsCompact K) (n : ℕ) (s : S) :
    IsCompact (T.cover K n s) := by
  induction n generalizing s with
  | zero =>
    simp only [cover]
    split
    · exact isCompact_empty
    · exact hK
  | succ n ih =>
    simp only [cover]
    split
    · exact isCompact_iUnion fun i => (ih _).image (T.cont s i)
    · exact hK

theorem volume {K : Set X} (hK : IsCompact K) (n : ℕ) (s : S) :
    ν.real (T.cover K n s) ≤ Real.exp (-H s) * ν.real K := by
  have zero (t : S) (ht : ¬ 0 < H t) :
      ν.real K ≤ Real.exp (-H t) * ν.real K :=
    le_mul_of_one_le_left measureReal_nonneg (Real.one_le_exp_iff.mpr (by linarith))
  induction n generalizing s with
  | zero =>
    simp only [cover]
    split
    · simpa only [measureReal_empty] using mul_nonneg (Real.exp_pos (-H s)).le
        (measureReal_nonneg (μ := ν) (s := K))
    · exact zero s ‹_›
  | succ n ih =>
    simp only [cover]
    split
    next =>
      apply (measureReal_iUnion_fintype_le _).trans
      calc
        _ ≤ ∑ i, P.p s i * (Real.exp (-H s) * ν.real K) := by
          apply sum_le_sum
          intro i _
          let t := P.move s i
          have k := mul_le_mul_of_nonneg_left (ih t)
            (mul_nonneg (P.nonneg s i) (Real.exp_pos (H t - H s)).le)
          apply ((T.expand s i _ (T.compact hK n t)).trans k).trans_eq
          rw [mul_assoc (P.p s i), ← mul_assoc (Real.exp _), ← Real.exp_add,
            show H t - H s + -H t = -H s by ring]
        _ = _ := by rw [← sum_mul, P.total, one_mul]
    next ht => exact zero s ht

theorem loss [∀ s, IsProbabilityMeasure (μ s)] [T2Space X] [OpensMeasurableSpace X] {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 ≤ ε)
    (tail : ∀ s, (μ s).real Kᶜ ≤ ε) (n : ℕ) (s : S) :
    (μ s).real (T.cover K n s)ᶜ ≤ P.live H n s + ε := by
  induction n generalizing s with
  | zero =>
    simp only [cover, Chain.live]
    split
    · exact measureReal_le_one.trans (le_add_of_nonneg_right hε)
    · simpa only [zero_add] using tail s
  | succ n ih =>
    have m := (T.compact hK (n+1) s).measurableSet.compl
    simp only [cover, Chain.live] at m ⊢
    split
    next hs =>
      rw [if_pos hs] at m
      rw [T.push s _ m]
      calc
        _ ≤ P.step (fun t => P.live H n t + ε) s := by
          apply sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (P.nonneg s i)
          refine le_trans (measureReal_mono ?_) (ih _)
          intro x hx hy
          exact hx (Set.mem_iUnion.mpr ⟨i,x,hy,rfl⟩)
        _ = _ := by rw [P.step_add, P.step_const]
    next => simpa only [zero_add] using tail s

end Images
end FlagRecovery.Barrier
end

/-! ### MutualCover -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory Filter Topology
open scoped ENNReal

theorem common_part {X : Type*} [MeasurableSpace X]
    {μ ν ξ : Measure X} [IsFiniteMeasure μ] (hm : ξ ≤ μ) (hv : ξ ≤ ν)
    {E : Set X} (hE : ν E ≠ ∞) :
    ξ.real Set.univ ≤ ν.real E + μ.real Eᶜ := by
  calc
    _ = ξ.real (E ∪ Eᶜ) := by rw [Set.union_compl_self]
    _ ≤ ξ.real E + ξ.real Eᶜ := measureReal_union_le _ _
    _ ≤ _ := add_le_add (ENNReal.toReal_mono hE (Measure.le_iff'.mp hv E))
      (ENNReal.toReal_mono (measure_ne_top μ Eᶜ) (Measure.le_iff'.mp hm Eᶜ))

/-- Separation by compact sets yields actual mutual singularity. -/
theorem singular_of_covers {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ ε : ℝ, 0 < ε → ∃ E : Set X, IsCompact E ∧ ν.real E + μ.real Eᶜ ≤ ε) :
    μ ⟂ₘ ν := by
  apply Measure.mutuallySingular_of_disjoint
  intro ξ hm hv
  have hz : ξ.real Set.univ = 0 := by
    by_contra hn
    have hp : 0 < ξ.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    obtain ⟨E,hE,he⟩ := h _ (half_pos hp)
    have hu := (common_part hm hv (hE.measure_lt_top (μ := ν)).ne).trans he
    linarith
  have hf := ne_top_of_le_ne_top (measure_ne_top μ Set.univ)
    (Measure.le_iff'.mp hm Set.univ)
  have hzero := Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff hf).mp hz)
  rw [hzero]
  exact le_rfl

theorem walk_survives_rarely {S I : Type*} [Fintype I] {P : Chain S I}
    {M H : S → ℝ} {D J : ℝ} (w : Walk P H M D J) {b : ℕ} {v : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hv : 0 < v) (s : S) (hs : 0 < H s) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, P.live H n s ≤ ε := by
  have ht := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    ((1 + (b:ℝ)/Walk.price b J v) * (M s + Walk.margin b D J))
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (gt_mem_nhds he))).exists
  exact ⟨n, (w.survival var hv n hn s hs).trans h.le⟩
end FlagRecovery.Barrier
end

/-! ### SingularTransport -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory

variable {S I X : Type*} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]
    [T2Space X] [OpensMeasurableSpace X]

open Filter Topology

namespace Images

variable {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    {μ : S → Measure X} {ν : Measure X} [∀ s, IsProbabilityMeasure (μ s)]
    [IsFiniteMeasureOnCompacts ν] (T : Images P H μ ν)

include T

/-- With a uniformly tight family it is enough to start arbitrarily high.
    No bounded support, separation or injectivity assumption occurs. -/
theorem singular (w : Walk P H M D J) {b : ℕ} {v : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hv : 0 < v)
    (tight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ∀ s, (μ s).real Kᶜ ≤ ε)
    {ρ : Measure X} [IsProbabilityMeasure ρ]
    (start : ∀ L : ℝ, ∃ s, μ s = ρ ∧ L < H s) :
    ρ ⟂ₘ ν := by
  apply singular_of_covers
  intro ε he
  have hsmall : 0 < ε/3 := by positivity
  obtain ⟨K,hK,htail⟩ := tight _ hsmall
  have ht : Tendsto (fun x : ℝ => Real.exp (-x) * ν.real K) atTop (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (ν.real K)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hsmall))
  obtain ⟨s,hr,hs⟩ := start (max L 0)
  have h₁ : L ≤ H s := (le_max_left _ _).trans hs.le
  have h₂ : 0 < H s := (le_max_right _ _).trans_lt hs
  obtain ⟨n,hn⟩ := walk_survives_rarely w var hv s h₂ hsmall
  refine ⟨T.cover K n s, T.compact hK n s, ?_⟩
  have vol : ν.real (T.cover K n s) ≤ ε/3 :=
    (T.volume hK n s).trans (hL _ h₁).le
  have loss := T.loss hK hsmall.le htail n s
  rw [hr] at loss
  linarith

end Images
end FlagRecovery.Barrier
end

/-! ### LetterWalk -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Row

variable {I : Type*} [Fintype I] {p : I → ℝ}

/-- A homogeneous letter law, used with the true logarithmic Jacobian. -/
def chain (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (δ : I → ℝ) :
    Chain ℝ I where
  move := fun s i => s + δ i
  p := fun _ i => p i
  nonneg := fun _ i => (hp i).le
  total := fun _ => h1

def spread (p δ : I → ℝ) := ∑ i, p i * (δ i)^2

def jump (δ : I → ℝ) := ∑ i, |δ i|

theorem spread_pos (hp : ∀ i, 0 < p i) {δ : I → ℝ} (h : ∃ i, δ i ≠ 0) :
    0 < spread p δ := by
  obtain ⟨j,hj⟩ := h
  apply sum_pos'
  · exact fun i _ => mul_nonneg (hp i).le (sq_nonneg _)
  · exact ⟨j, mem_univ _, mul_pos (hp j) (sq_pos_of_ne_zero hj)⟩

theorem variance (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (δ : I → ℝ)
    (s : ℝ) :
    spread p δ ≤ (chain hp h1 δ).atTime (fun t => (id t - id s)^2) 1 s := by
  simp only [spread, Chain.atTime, Chain.step, chain, id, add_sub_cancel_left, le_refl]

theorem walk (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) {δ : I → ℝ}
    (hc : ∑ i, p i * δ i = 0) :
    Walk (chain hp h1 δ) id id 0 (jump δ) where
  D0 := le_rfl
  J0 := sum_nonneg fun _ _ => abs_nonneg _
  correct := fun s => by simp
  centred := by
    intro s
    simp only [Chain.step, chain, id, mul_add, sum_add_distrib, ← sum_mul, h1, hc,
      one_mul, add_zero]
  jump := by
    intro s i
    simp only [id, chain, add_sub_cancel_left]
    exact single_le_sum (f := fun j => |δ j|) (fun j _ => abs_nonneg _) (mem_univ i)

end Row
end FlagRecovery.Barrier
end

/-! ### LetterImages -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory
open scoped ENNReal

namespace Row

variable {I X : Type*} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]
    {p : I → ℝ} {μ ν : Measure X}

def system (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) {δ : I → ℝ}
    (f : I → X → X) (hcont : ∀ i, Continuous (f i))
    (hs : ∀ E, MeasurableSet E → μ.real E = ∑ i, p i * μ.real (f i ⁻¹' E))
    (vol : ∀ i K, IsCompact K → ν.real (f i '' K) ≤ p i * Real.exp (δ i) * ν.real K) :
    Images (chain hp h1 δ) id (fun _ => μ) ν where
  act := fun _ => f
  cont := fun _ => hcont
  push := fun _ => hs
  expand := by
    intro s i K hK
    simpa only [chain, id, add_sub_cancel_left] using vol i K hK

theorem tight [T2Space X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ]
    [μ.InnerRegularCompactLTTop] (ε : ℝ) (he : 0 < ε) :
    ∃ K, IsCompact K ∧ μ.real Kᶜ ≤ ε := by
  have h₁ := measure_ne_top μ Set.univ
  have h₂ := (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨K,_,hK,h⟩ := MeasurableSet.univ.exists_isCompact_diff_lt h₁ h₂
  rw [show (Set.univ \ K) = Kᶜ from Set.ext (fun _ =>
    ⟨fun hx => hx.2, fun hx => ⟨Set.mem_univ _, hx⟩⟩)] at h
  refine ⟨K, hK, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le).trans_eq
    (ENNReal.toReal_ofReal he.le)

/-- An invariant probability with nondegenerate centred log-volume bounds
    is singular, even in the presence of exact overlaps. -/
theorem singular [T2Space X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ]
    [μ.InnerRegularCompactLTTop] [IsFiniteMeasureOnCompacts ν]
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) {δ : I → ℝ}
    (hc : ∑ i, p i * δ i = 0) (hn : ∃ i, δ i ≠ 0)
    (f : I → X → X) (hcont : ∀ i, Continuous (f i))
    (hs : ∀ E, MeasurableSet E → μ.real E = ∑ i, p i * μ.real (f i ⁻¹' E))
    (vol : ∀ i K, IsCompact K → ν.real (f i '' K) ≤ p i * Real.exp (δ i) * ν.real K) :
    μ ⟂ₘ ν := by
  apply (system hp h1 f hcont hs vol).singular (walk hp h1 hc)
    (variance hp h1 δ) (spread_pos hp hn)
  · intro ε he
    obtain ⟨K,hK,htail⟩ := tight (μ := μ) ε he
    exact ⟨K,hK,fun _ => htail⟩
  · exact fun L => ⟨L+1,rfl,show L < L+1 by linarith⟩

end Row
end FlagRecovery.Barrier
end

/-! ### AffineSingular -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory

namespace Row

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    {ν μ : Measure E} [ν.IsAddHaarMeasure]

theorem affine_volume (A : E →ₗ[ℝ] E) (b : E) (K : Set E) :
    ν.real ((fun x => A x + b) '' K) = |A.det| * ν.real K := by
  have him : (fun x => A x + b) '' K = (fun x => x+b) '' (A '' K) :=
    (Set.image_image (fun x : E => x+b) (fun x : E => A x) K).symm
  rw [him, Measure.real, Set.image_add_right, measure_preimage_add_right,
    ν.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- Critical full-rank singularity. Stationarity is stated directly on Borel sets.
    No restriction on the translations, no separation and no common support
    assumption. Even the existence of the invariant probability is enough. -/
theorem singular_affine [Fintype I] [IsProbabilityMeasure μ]
    {p : I → ℝ} (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (A : I → E →ₗ[ℝ] E) (b : I → E)
    (hd : ∀ i, (A i).det ≠ 0)
    (hc : ∑ i, p i * (Real.log |(A i).det| - Real.log (p i)) = 0)
    (hn : ∃ i, |(A i).det| ≠ p i)
    (hs : ∀ L, MeasurableSet L →
      μ.real L = ∑ i, p i * μ.real ((fun x => A i x + b i) ⁻¹' L)) :
    μ ⟂ₘ ν := by
  have hlog : ∃ i, Real.log |(A i).det| - Real.log (p i) ≠ 0 := by
    obtain ⟨i,hi⟩ := hn
    refine ⟨i, fun he => hi ?_⟩
    have h := congrArg Real.exp (sub_eq_zero.mp he)
    rwa [Real.exp_log (abs_pos.mpr (hd i)), Real.exp_log (hp i)] at h
  apply singular hp h1 hc hlog (fun i x => A i x + b i)
    (fun i => (A i).continuous_of_finiteDimensional.add continuous_const) hs
  intro i K _
  rw [affine_volume, Real.exp_sub, Real.exp_log (abs_pos.mpr (hd i)), Real.exp_log (hp i),
    mul_div_cancel₀ _ (hp i).ne']

end Row
end FlagRecovery.Barrier
end
