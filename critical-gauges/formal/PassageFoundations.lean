import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! ### BarrierKernel -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

/-- A possibly infinite state space with a finite set of choices at each step. -/
structure Chain (S I : Type*) [Fintype I] where
  move : S → I → S
  p : S → I → ℝ
  nonneg : ∀ s i, 0 ≤ p s i
  total : ∀ s, ∑ i, p s i = 1

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I)

/-- Conditional expectation after one step. -/
def step (f : S → ℝ) (s : S) : ℝ := ∑ i, P.p s i * f (P.move s i)

def atTime (f : S → ℝ) : ℕ → S → ℝ
  | 0 => f
  | n + 1 => P.step (atTime f n)

theorem time_zero (f : S → ℝ) : P.atTime f 0 = f := rfl

theorem time_succ (f : S → ℝ) (n : ℕ) :
    P.atTime f (n+1) = P.step (P.atTime f n) := rfl

theorem step_mono {f g : S → ℝ} {s : S}
    (h : ∀ i, f (P.move s i) ≤ g (P.move s i)) : P.step f s ≤ P.step g s :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg _ _)

theorem step_const (a : ℝ) (s : S) : P.step (fun _ => a) s = a := by
  rw [step, ← sum_mul, P.total, one_mul]

theorem step_smul (a : ℝ) (f : S → ℝ) (s : S) :
    P.step (fun t => a * f t) s = a * P.step f s := by
  unfold step
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem step_add (f g : S → ℝ) (s : S) :
    P.step (fun t => f t + g t) s = P.step f s + P.step g s := by
  simp only [step, mul_add, sum_add_distrib]

theorem step_sub (f g : S → ℝ) (s : S) :
    P.step (fun t => f t - g t) s = P.step f s - P.step g s := by
  simp only [step, mul_sub, sum_sub_distrib]

theorem step_sum {ι : Type*} (T : Finset ι) (f : ι → S → ℝ) (s : S) :
    P.step (fun t => ∑ j ∈ T, f j t) s = ∑ j ∈ T, P.step (f j) s := by
  simp only [step, mul_sum]
  rw [sum_comm]

theorem time_const (a : ℝ) (n : ℕ) (s : S) :
    P.atTime (fun _ => a) n s = a := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [time_succ, funext ih, step_const]

theorem time_smul (a : ℝ) (f : S → ℝ) (n : ℕ) :
    P.atTime (fun t => a * f t) n = fun s => a * P.atTime f n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [time_succ, ih, step_smul, time_succ]

theorem time_add (f g : S → ℝ) (n : ℕ) :
    P.atTime (fun t => f t + g t) n = fun s => P.atTime f n s + P.atTime g n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [time_succ, ih, step_add, time_succ, time_succ]

theorem time_sub (f g : S → ℝ) (n : ℕ) :
    P.atTime (fun t => f t - g t) n = fun s => P.atTime f n s - P.atTime g n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [time_succ, ih, step_sub, time_succ, time_succ]

/-- The occupation sum up to time n, stopping before the first nonpositive height.
    In particular it is zero if the starting height is nonpositive. -/
def killed (H f : S → ℝ) : ℕ → S → ℝ
  | 0 => fun _ => 0
  | n+1 => fun s => if 0 < H s then f s + P.step (killed H f n) s else 0

theorem killed_mono (H : S → ℝ) {f g : S → ℝ}
    (hfg : ∀ s, 0 < H s → f s ≤ g s) (n : ℕ) (s : S) :
    P.killed H f n s ≤ P.killed H g n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [killed]
    split
    · exact add_le_add (hfg s ‹_›) (P.step_mono fun _ => ih _)
    · exact le_rfl

theorem killed_smul (H f : S → ℝ) (a : ℝ) (n : ℕ) :
    P.killed H (fun t => a * f t) n = fun s => a * P.killed H f n s := by
  induction n with
  | zero => simp [killed]
  | succ n ih =>
    funext s
    simp only [killed, ih]
    split
    · rw [step_smul, mul_add]
    · rw [mul_zero]

end Chain
end FlagRecovery.Barrier
end

/-! ### PoissonSeries -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I)

/-- Uniform summability of the iterates of a centred observable. -/
def Decays (f : S → ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Summable e ∧ ∀ n s, |P.atTime f n s| ≤ e n

def poisson (f : S → ℝ) (s : S) : ℝ :=
  ∑' n, P.atTime f n s

variable {P}

theorem Decays.summable {f : S → ℝ} (h : P.Decays f) (s : S) :
    Summable (fun n => P.atTime f n s) := by
  obtain ⟨e,he,hb⟩ := h
  apply Summable.of_norm_bounded he
  exact fun i => by rw [Real.norm_eq_abs]; exact hb i s

theorem Decays.bound {f : S → ℝ} (h : P.Decays f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |P.poisson f s| ≤ C := by
  obtain ⟨e,he,hb⟩ := h
  refine ⟨|∑' n, e n|, abs_nonneg _, fun s => ?_⟩
  have h₁ (i : ℕ) : ‖P.atTime f i s‖ ≤ e i := by rw [Real.norm_eq_abs]; exact hb i s
  have h₂ : Summable (fun i => ‖P.atTime f i s‖) :=
    Summable.of_norm_bounded he (fun i => by rw [norm_norm]; exact h₁ i)
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm h₂).trans
    ((h₂.tsum_le_tsum h₁ he).trans (le_abs_self _))

theorem Decays.equation {f : S → ℝ} (h : P.Decays f) (s : S) :
    P.poisson f s = f s + P.step (P.poisson f) s := by
  have tail : HasSum (fun k => P.atTime f (k+1) s) (P.step (P.poisson f) s) := by
    simp only [time_succ, step]
    apply hasSum_sum (f := fun i k => P.p s i * P.atTime f k (P.move s i))
    exact fun i _ => (h.summable (P.move s i)).hasSum.mul_left _
  exact (h.summable s).tsum_eq_zero_add.trans (congrArg (f s + ·) tail.tsum_eq)

theorem decays_of_geometric {f : S → ℝ} {C r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n s, |P.atTime f n s| ≤ C * r^n) : P.Decays f :=
  ⟨_, (summable_geometric_of_lt_one hr hr').mul_left C, h⟩

end Chain
end FlagRecovery.Barrier
end

/-! ### BarrierExponential -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

/-- A quadratic lower bound with only a lower cutoff on the increment.
    This avoids dependence exponential in the largest allowed block jump. -/
theorem exponential_gain {x B : ℝ} (hB : 0 ≤ B) (hx : -B ≤ x) :
    1 + x + (4 * (1 + B))⁻¹ * x^2 ≤ Real.exp x := by
  have hpos : 0 < 4 * (1 + B) := by positivity
  rcases le_total (-2 : ℝ) x with hs | hs
  · have hhalf : 0 ≤ x / 2 + 1 := by linarith
    have h := mul_self_le_mul_self hhalf (Real.add_one_le_exp (x/2))
    rw [← Real.exp_add, show x / 2 + x / 2 = x by ring] at h
    have hq : (4 * (1 + B))⁻¹ * x^2 ≤ x^2 / 4 := by
      rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith)
    nlinarith
  · have hq : (4 * (1 + B))⁻¹ * x^2 ≤ -x / 4 := by
      rw [← div_eq_inv_mul, div_le_iff₀ hpos]
      nlinarith [mul_nonneg (show 0 ≤ -x by linarith) (show 0 ≤ x+B by linarith)]
    linarith [Real.exp_pos x]

theorem gain_jump {s t θ B : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hB : 0 ≤ B) (h : t ≤ s + B) :
    Real.exp (-θ*s) *
      (1 + -θ * (t-s) + ((4 * (1+B))⁻¹ * θ^2) * (t-s)^2) ≤
       Real.exp (-θ*t) := by
  have hl : -B ≤ -θ * (t-s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ') hB]
  have hx := mul_le_mul_of_nonneg_left (exponential_gain hB hl)
    (Real.exp_pos (-θ*s)).le
  rw [← Real.exp_add, show -θ*s + -θ*(t-s) = -θ*t by ring] at hx
  convert hx using 1
  ring

end FlagRecovery.Barrier
end

/-! ### CorrectedWalk -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

variable {S I : Type*} [Fintype I]

/-- The corrected height M lies within D of H and has jumps of size at most J. -/
structure Walk (P : Chain S I) (H M : S → ℝ) (D J : ℝ) : Prop where
  D0 : 0 ≤ D
  J0 : 0 ≤ J
  correct : ∀ s, |M s - H s| ≤ D
  centred : ∀ s, P.step M s = M s
  jump : ∀ s i, |M (P.move s i) - M s| ≤ J

namespace Walk

variable {P : Chain S I} {H M : S → ℝ} {D J : ℝ} (w : Walk P H M D J)

include w

theorem centre (n : ℕ) : P.atTime M n = M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [P.time_succ, ih]
    exact funext w.centred

theorem time_band {f g : S → ℝ} (s : S) (n : ℕ)
    (h : ∀ t, |M t - M s| ≤ (n : ℝ) * J → f t ≤ g t) :
    P.atTime f n s ≤ P.atTime g n s := by
  induction n generalizing s with
  | zero => exact h s (by simp)
  | succ n ih =>
    apply P.step_mono
    intro i
    refine ih _ (fun t ht => h _ ?_)
    have hi := w.jump s i
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (abs_sub_le (M t) (M (P.move s i)) (M s)).trans (add_le_add ht hi)

/-- A lower bound on the conditional variance is needed only over a block.
    The appearing quantity is the second moment about the actual starting height. -/
theorem block_drift {s : S} {n : ℕ} {v θ : ℝ}
    (var : v ≤ P.atTime (fun t => (M t - M s)^2) n s)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    Real.exp (-θ*M s) * (1 + (4 * (1 + (n : ℝ) * J))⁻¹ * θ^2 * v) ≤
      P.atTime (fun t => Real.exp (-θ*M t)) n s := by
  let d := (4 * (1 + (n : ℝ) * J))⁻¹ * θ^2
  have hJ := w.J0
  have hd : 0 ≤ d := by unfold d; positivity
  have h := w.time_band
    (f := fun t => Real.exp (-θ*M s) * (1 + -θ * (M t-M s) + d * (M t-M s)^2))
    (g := fun t => Real.exp (-θ*M t)) s n (fun t ht =>
      gain_jump hθ hθ' (by positivity)
        (by linarith [(le_abs_self _).trans ht]))
  simp only [P.time_smul, P.time_add, P.time_sub, P.time_const, w.centre,
    sub_self, mul_zero, add_zero] at h
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ))
    (mul_le_mul_of_nonneg_left var hd)) (Real.exp_pos _).le) h

end Walk

end FlagRecovery.Barrier
end

/-! ### VarianceClock -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

include w

/-- Recentring the second moment costs exactly one square, since M is harmonic. -/
theorem variance_origin (x : ℝ) (s : S) :
    P.step (fun t => (M t - x)^2) s =
      P.step (fun t => (M t - M s)^2) s + (M s - x)^2 := by
  have h : (fun t => (M t - x)^2) = (fun t => (M t - M s)^2 +
      (2*(M s-x))*(M t-M s) + (M s-x)^2) := by
    funext t
    ring
  rw [h, P.step_add, P.step_add, P.step_smul, P.step_sub, P.step_const, P.step_const,
    w.centred, sub_self, mul_zero, add_zero]

/-- Exact mean quadratic variation from a bounded correction of the heat time. -/
theorem variance_clock {q : S → ℝ} {a : ℝ}
    (corr : ∀ s, P.step (fun t => (M t - M s)^2) s = a * (1 + q s - P.step q s))
    (n : ℕ) (s : S) (x : ℝ) :
    P.atTime (fun t => (M t - x)^2) n s =
      (M s - x)^2 + a * ((n:ℝ) + q s - P.atTime q n s) := by
  induction n generalizing s with
  | zero => simp [Chain.time_zero]
  | succ n ih =>
    rw [P.time_succ, funext ih, P.step_add, P.step_smul, P.step_sub, P.step_add,
      P.step_const, w.variance_origin x s, corr s, P.time_succ, Nat.cast_succ]
    ring

theorem variance_block {q : S → ℝ} {a L : ℝ}
    (corr : ∀ s, P.step (fun t => (M t - M s)^2) s = a * (1 + q s - P.step q s))
    (ha : 0 < a) (bound : ∀ s, |q s| ≤ L) :
    ∃ b : ℕ, ∀ s, a ≤ P.atTime (fun t => (M t - M s)^2) b s := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1+2*L)
  refine ⟨b,fun s => ?_⟩
  have h := w.time_band (f := q) (g := fun _ => L) s b
    (fun t _ => (abs_le.mp (bound t)).2)
  rw [P.time_const] at h
  rw [w.variance_clock corr b s (M s), sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact le_mul_of_one_le_right ha.le (by linarith [(abs_le.mp (bound s)).1])

end Walk
end FlagRecovery.Barrier
end

/-! ### ProjectiveLift -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

variable {S I : Type*} [Fintype I]

/-- Accumulate log-volume increments over the same letter process.
    Neither the state nor the probabilities depend on the height. -/
def Chain.lift (P : Chain S I) (g : S → I → ℝ) : Chain (S × ℝ) I where
  move := fun s i => (P.move s.1 i, s.2 + g s.1 i)
  p := fun s => P.p s.1
  total := fun s => P.total s.1
  nonneg := fun s => P.nonneg s.1

namespace Chain

def increment (P : Chain S I) (g : S → I → ℝ) (ψ : S → ℝ) (s : S) (i : I) :=
  g s i + ψ (P.move s i) - ψ s

def raised (ψ : S → ℝ) (p : S × ℝ) := p.2 + ψ p.1

variable (P : Chain S I) (g : S → I → ℝ) (ψ : S → ℝ)

theorem jump_eq (s : S × ℝ) (i : I) :
    raised ψ ((P.lift g).move s i) - raised ψ s = P.increment g ψ s.1 i := by
  simp only [raised, lift, increment]
  ring

theorem lift_walk {D J : ℝ} (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hψ : ∀ s, |ψ s| ≤ D)
    (center : ∀ s, ∑ i, P.p s i * P.increment g ψ s i = 0)
    (bound : ∀ s i, |P.increment g ψ s i| ≤ J) :
    Walk (P.lift g) Prod.snd (raised ψ) D J where
  D0 := hD
  J0 := hJ
  correct := fun s => by simpa only [raised, add_sub_cancel_left] using hψ s.1
  centred := by
    intro s
    apply sub_eq_zero.mp
    calc
      _ = ∑ i, P.p s.1 i * (raised ψ ((P.lift g).move s i) - raised ψ s) := by
        rw [show (∑ i, P.p s.1 i * (raised ψ ((P.lift g).move s i) - raised ψ s)) =
          (P.lift g).step (fun t => raised ψ t - raised ψ s) s from rfl,
          step_sub, step_const]
      _ = _ := by simp only [P.jump_eq, center]
  jump := by
    intro s i
    rw [P.jump_eq]
    exact bound _ _

theorem lift_variance {q : S → ℝ} {a D J L : ℝ}
    (w : Walk (P.lift g) Prod.snd (raised ψ) D J)
    (clock : ∀ s, ∑ i, P.p s i * (P.increment g ψ s i)^2 =
      a * (1 + q s - P.step q s))
    (ha : 0 < a) (bq : ∀ s, |q s| ≤ L) :
    ∃ b : ℕ, ∀ s, a ≤ (P.lift g).atTime
        (fun t => (raised ψ t - raised ψ s)^2) b s := by
  refine w.variance_block (q := fun s => q s.1) ?_ ha (fun s => bq s.1)
  intro s
  rw [step]
  simp only [P.jump_eq]
  exact clock s.1

end Chain
end FlagRecovery.Barrier
end

/-! ### MomentCorrections -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I) (g : S → I → ℝ)

def drift (s : S) := ∑ i, P.p s i * g s i

def corrected := P.increment g (P.poisson (P.drift g))

def second (s : S) := ∑ i, P.p s i * (P.corrected g s i)^2

theorem mean_zero (h : P.Decays (P.drift g)) (s : S) :
    ∑ i, P.p s i * P.corrected g s i = 0 := by
  have ht := h.equation s
  unfold step drift at ht
  unfold corrected increment drift
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    P.total, one_mul]
  linarith

theorem corrected_bound {G D : ℝ} (b : ∀ s i, |g s i| ≤ G)
    (he : ∀ s, |P.poisson (P.drift g) s| ≤ D) (s : S) (i : I) :
    |P.corrected g s i| ≤ G+D+D := by
  unfold corrected increment
  apply (abs_sub _ _).trans
  exact add_le_add ((abs_add_le _ _).trans (add_le_add (b _ _) (he _))) (he _)

theorem second_clock {a : ℝ} (ha : 0 < a)
    (h : P.Decays (fun s => P.second g s - a)) :
    ∃ (q : S → ℝ) (L : ℝ), (∀ s, |q s| ≤ L) ∧
      ∀ s, P.second g s = a * (1 + q s - P.step q s) := by
  let f := fun s => P.second g s - a
  obtain ⟨D,_,b⟩ := h.bound
  refine ⟨fun s => a⁻¹ * P.poisson f s, a⁻¹ * D, fun s => ?_, fun s => ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
    exact mul_le_mul_of_nonneg_left (b s) (inv_pos.mpr ha).le
  rw [P.step_smul]
  have eq : P.poisson f s = (P.second g s - a) + P.step (P.poisson f) s := h.equation s
  rw [mul_sub, mul_add, mul_one, ← mul_assoc, ← mul_assoc a a⁻¹,
      mul_inv_cancel₀ ha.ne', one_mul, one_mul]
  linarith

end Chain
end FlagRecovery.Barrier
end

/-! ### PositiveSpread -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I)

theorem time_mono {f g : S → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) (s : S) :
    P.atTime f n s ≤ P.atTime g n s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih => exact P.step_mono fun _ => ih _

theorem time_le_self (f : S → ℝ) (sup : ∀ s, P.step f s ≤ f s) (n : ℕ) (s : S) :
    P.atTime f n s ≤ f s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih => exact (P.step_mono fun _ => ih _).trans (sup s)

def rawSecond (g : S → I → ℝ) (s : S) (n : ℕ) :=
  (P.lift g).atTime (fun t => t.2^2) n (s,0)

variable {P} {g : S → I → ℝ}

theorem super_variance {D J : ℝ} {ψ : S → ℝ} (w : Walk (P.lift g) Prod.snd (raised ψ) D J)
    (h : S → ℝ) (hh : ∀ s, (∑ i, P.p s i * (P.increment g ψ s i)^2) + P.step h s ≤ h s)
    (s : S × ℝ) :
    (P.lift g).step (fun t => (raised ψ t)^2 + h t.1) s ≤ (raised ψ s)^2 + h s.1 := by
  have hv := w.variance_origin 0 s
  simp only [sub_zero] at hv
  rw [step_add, hv]
  have hsq : (P.lift g).step (fun t => (raised ψ t - raised ψ s)^2) s =
      ∑ i, P.p s.1 i * (P.increment g ψ s.1 i)^2 := by
    rw [step]
    simp only [P.jump_eq]
    rfl
  rw [hsq, add_comm _ ((raised ψ s)^2), add_assoc]
  exact add_le_add (le_refl _) (hh _)

theorem positive_spread {a G : ℝ}
    (hG : 0 ≤ G) (bg : ∀ s i, |g s i| ≤ G)
    (h₁ : P.Decays (P.drift g))
    (h₂ : P.Decays (fun s => P.second g s - a))
    {s : S} (unbd : ∀ C : ℝ, ∃ n, C < P.rawSecond g s n) :
    0 < a := by
  by_contra! ha
  let ψ := P.poisson (P.drift g)
  let h := P.poisson (fun s => P.second g s - a)
  let F := fun t : S × ℝ => (raised ψ t)^2 + h t.1
  obtain ⟨D,hD,bψ⟩ := h₁.bound
  obtain ⟨L,_,bh⟩ := h₂.bound
  have w : Walk (P.lift g) Prod.snd (raised ψ) D (G+D+D) :=
    P.lift_walk g ψ hD (by positivity) bψ (P.mean_zero g h₁) (P.corrected_bound g bg bψ)
  have hs (t : S × ℝ) : (P.lift g).step F t ≤ F t := by
    refine super_variance w h (fun r => ?_) t
    change P.second g r + P.step h r ≤ h r
    have eq : h r = P.second g r - a + P.step h r := h₂.equation r
    linarith
  have dom (t : S × ℝ) : t.2^2 ≤ 2*F t + (2*D^2+2*L) := by
    have h1 : -L ≤ h t.1 := (abs_le.mp (bh t.1)).1
    have h2 : (ψ t.1)^2 ≤ D^2 := sq_le_sq' (abs_le.mp (bψ t.1)).1 (abs_le.mp (bψ t.1)).2
    unfold F raised
    linarith [sq_nonneg (t.2+2*ψ t.1)]
  obtain ⟨n,hn⟩ := unbd (2*F (s,0) + (2*D^2+2*L))
  have bound := (P.lift g).time_mono dom n (s,0)
  simp only [time_add, time_const, time_smul] at bound
  unfold rawSecond at hn
  linarith [(P.lift g).time_le_self F hs n (s,0)]

end Chain
end FlagRecovery.Barrier
end

/-! ### SurvivalPotential -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Chain

variable {S I : Type*} [Fintype I] (P : Chain S I)

/-- The probability that the initial height and the next n heights are all positive. -/
def live (H : S → ℝ) : ℕ → S → ℝ
  | 0 => fun s => if 0 < H s then 1 else 0
  | n+1 => fun s => if 0 < H s then P.step (live H n) s else 0

theorem live_le (H : S → ℝ) (n : ℕ) (s : S) : P.live H n s ≤ 1 := by
  induction n generalizing s with
  | zero =>
    simp only [live]
    split <;> norm_num
  | succ n ih =>
    simp only [live]
    split
    · exact (P.step_mono (g := fun _ => 1) (fun _ => ih _)).trans_eq (P.step_const 1 s)
    · norm_num

/-- A finite-horizon survival bound. The state need only be valid when active
    and at the first overshoot. K is harmonic at active states. -/
theorem live_potential (H W K : S → ℝ) (valid : S → Prop) {d θ : ℝ}
    (hd : 0 ≤ d) (hθ : 0 ≤ θ)
    (showW : ∀ s, valid s → 0 ≤ W s)
    (showK : ∀ s, valid s → 0 ≤ K s)
    (after : ∀ s, 0 < H s → ∀ i, valid (P.move s i))
    (harmonic : ∀ s, 0 < H s → P.step K s = K s)
    (drift : ∀ s, 0 < H s → P.step W s + d ≤ W s + d * θ * K s)
    (n : ℕ) (s : S) (hs : valid s) :
    (n : ℝ) * d * P.live H n s ≤ W s + ((n : ℝ) * d * θ) * K s := by
  induction n generalizing s with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using showW s hs
  | succ n ih =>
    by_cases hit : 0 < H s
    · have hi := P.step_mono (s := s)
        (f := fun x => (n : ℝ) * d * P.live H n x)
        (g := fun x => W x + ((n : ℝ) * d * θ) * K x)
        (fun i => ih _ (after s hit i))
      rw [P.step_smul, P.step_add, P.step_smul, harmonic s hit] at hi
      have one := mul_le_mul_of_nonneg_left (P.live_le H (n+1) s) hd
      simp only [live, if_pos hit] at one ⊢
      rw [Nat.cast_succ]
      linarith [drift s hit]
    · simp only [live, if_neg hit, mul_zero]
      have := showW s hs
      have := showK s hs
      positivity

end Chain

end FlagRecovery.Barrier
end
