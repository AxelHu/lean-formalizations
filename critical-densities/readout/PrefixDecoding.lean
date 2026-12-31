import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ChannelEstimates
import Mathlib.Data.Real.Sqrt

/-! ### ReadPosterior -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! At a sampled word the near and far parts of a posterior are
compared to minima on complementary intervals of the walk. -/

open Real

/-- Bounds for the numerator of a conditional prefix probability.
The amplitudes are normalized by the same volume on every interval. -/
structure Envelope (mass depth loss : ℝ) : Prop where
  lower : exp (depth - loss) ≤ mass
  upper : mass ≤ exp (depth + loss)

namespace Envelope

variable {a b x y d : ℝ}

theorem positive (h : Envelope a x d) : 0 < a :=
  lt_of_lt_of_le (exp_pos _) h.lower

theorem log_bounds (h : Envelope a x d) :
    x - d ≤ log a ∧ log a ≤ x + d :=
  ⟨(le_log_iff_exp_le h.positive).2 h.lower, (log_le_iff_le_exp h.positive).2 h.upper⟩

theorem prefix_cost (ha : Envelope a x d) (hb : Envelope b y d) :
    |(-log (a / b)) - (y - x)| ≤ 2 * d := by
  rw [log_div ha.positive.ne' hb.positive.ne', abs_le]
  constructor <;> linarith [ha.log_bounds.1, ha.log_bounds.2, hb.log_bounds.1, hb.log_bounds.2]

theorem unlikely (ha : a ≤ exp (x + d)) (hb : Envelope b y d) :
    a / b ≤ exp (2 * d - (y - x)) := by
  rw [show 2 * d - (y - x) = (x + d) - (y - d) by ring, exp_sub]
  exact div_le_div₀ (exp_pos _).le ha (exp_pos _) hb.lower

theorem decodes (ha : b - a ≤ exp (x + d)) (hb : Envelope b y d) :
    1 - exp (2 * d - (y - x)) ≤ a / b := by
  have h := unlikely ha hb
  rw [sub_div, div_self hb.positive.ne'] at h
  linarith

end Envelope

end CriticalReadout
end

/-! ### ReadGuess -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! Guessing a prefix given a posterior q. Solutions are compared on
the same hidden sample with an event G that need not be observable. -/

open Real

namespace Law

variable {α β : Type*} [Fintype α]
variable (q : Law α) (label : α → β) (G : α → Prop)

def hit (b : β) := q.avg fun i => if label i = b then (1:ℝ) else 0

def chance := q.avg fun i => if G i then (1:ℝ) else 0

def miss := q.avg fun i => |q.hit label (label i) - if G i then (1:ℝ) else 0|

lemma mono_const {f : α → ℝ} {x : ℝ} (h : ∀ i, f i ≤ x) : q.avg f ≤ x :=
  (q.le (g := fun _ => x) h).trans_eq (q.const x)

lemma nonneg_avg {f : α → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ q.avg f :=
  (q.const 0).symm.trans_le (q.le h)

lemma hit_bounds (b : β) : 0 ≤ q.hit label b ∧ q.hit label b ≤ 1 := by
  constructor
  · apply q.nonneg_avg
    intro i
    split <;> norm_num
  · apply q.mono_const
    intro i
    split <;> norm_num

lemma collision_le {b : β} (hb : ∀ i, q.hit label (label i) ≤ q.hit label b) :
    q.avg (fun i => q.hit label (label i)) ≤ q.hit label b :=
  q.mono_const hb

lemma event_le_collision :
    q.chance G ≤ q.avg (fun i => q.hit label (label i)) + q.miss label G := by
  unfold chance miss
  rw [← q.add]
  apply q.le
  intro i
  linarith [neg_le_abs (q.hit label (label i) - if G i then (1:ℝ) else 0)]

theorem guess_upper (b : β) :
    q.hit label b ≤ q.chance G + Real.sqrt (q.miss label G) := by
  let r := fun i => if label i = b ∧ ¬G i then (1:ℝ) else 0
  have hn : 0 ≤ q.avg r := by
    apply q.nonneg_avg
    intro i
    unfold r
    split <;> norm_num
  have hq : q.avg r ≤ q.hit label b := by
    apply q.le
    intro i
    unfold r
    split
    · next h => simp [h.1]
    · split <;> norm_num
  have hd : q.hit label b ≤ q.chance G + q.avg r := by
    unfold hit chance
    rw [← q.add]
    apply q.le
    intro i
    by_cases hi : label i = b <;> by_cases hg : G i <;> norm_num [r,hi,hg]
  have hu : q.hit label b * q.avg r ≤ q.miss label G := by
    unfold miss
    rw [← q.scale]
    apply q.le
    intro i
    unfold r
    split
    · next h => simp [h.1,h.2,le_abs_self]
    · rw [mul_zero]; exact abs_nonneg _
  have hs : q.avg r ^ 2 ≤ q.miss label G :=
    (sq (q.avg r)).trans_le ((mul_le_mul_of_nonneg_right hq hn).trans hu)
  exact hd.trans (add_le_add le_rfl (le_sqrt_of_sq_le hs))

theorem guess_lower {b : β} (hb : ∀ i, q.hit label (label i) ≤ q.hit label b) :
    q.chance G ≤ q.hit label b + q.miss label G :=
  (q.event_le_collision label G).trans (add_le_add (q.collision_le label hb) le_rfl)

end Law

end CriticalReadout
end

/-! ### ReadDecision -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! A finite decoding theorem, including the price of ambiguous
cut locations. The target event is not assumed to be observable. -/

open Real Filter Topology

namespace Channel

variable {α β γ : Type*} [Fintype α] [Fintype β]

def success (c : Channel α β) (label : α → γ) (decision : β → γ) : ℝ :=
  c.out.avg fun y => (c.post y).hit label (decision y)

def event (c : Channel α β) (G : α → Prop) : ℝ :=
  c.out.avg fun y => (c.post y).chance G

def error (c : Channel α β) (label : α → γ) (G : α → Prop) : ℝ :=
  c.out.avg fun y => (c.post y).miss label G

def optimal (c : Channel α β) (label : α → γ) (decision : β → γ) : Prop :=
  ∀ y i, (c.post y).hit label (label i) ≤ (c.post y).hit label (decision y)

lemma decoding_bounds (c : Channel α β) (label : α → γ) (G : α → Prop)
    (decision : β → γ) (hd : c.optimal label decision) :
    c.event G - c.error label G ≤ c.success label decision ∧
    c.success label decision ≤ c.event G + √(c.error label G) := by
  unfold event error success
  constructor
  · rw [sub_le_iff_le_add, ← c.out.add]
    exact c.out.le fun y => (c.post y).guess_lower label G (hd y)
  · have hn : ∀ y, 0 ≤ (c.post y).miss label G := fun y =>
      (c.post y).nonneg_avg fun _ => abs_nonneg _
    have h := c.out.le fun y => (c.post y).guess_upper label G (decision y)
    rw [c.out.add] at h
    refine h.trans (add_le_add le_rfl (le_sqrt_of_sq_le ?_))
    refine (c.out.square _).trans ?_
    simp_rw [Real.sq_sqrt (hn _)]
    exact le_rfl

variable {A B Γ : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]

theorem decoding_limit (c : ∀ n, Channel (A n) (B n))
    (label : ∀ n, A n → Γ n) (G : ∀ n, A n → Prop) (decision : ∀ n, B n → Γ n)
    (hd : ∀ n, (c n).optimal (label n) (decision n)) {p : ℝ}
    (hG : Tendsto (fun n => (c n).event (G n)) atTop (𝓝 p))
    (he : Tendsto (fun n => (c n).error (label n) (G n)) atTop (𝓝 0)) :
    Tendsto (fun n => (c n).success (label n) (decision n)) atTop (𝓝 p) := by
  have hb := fun n => (c n).decoding_bounds (label n) (G n) (decision n) (hd n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun n => (hb n).1) (fun n => (hb n).2)
  · simpa only [sub_zero] using hG.sub he
  · simpa only [Real.sqrt_zero, add_zero] using hG.add he.sqrt

end Channel

end CriticalReadout
end

/-! ### ReadLocalRule -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! Conditional prefixes with a separated minimum on the two sides
of a cut. The deterministic bound is allowed to fail on a set of
addresses depending on the reading. -/

open Real

structure GapRule (p : ℝ) (afterCut : Prop) (d gap : ℝ) : Prop where
  separated : ∃ a b x y : ℝ, p = a / b ∧ Envelope b y d ∧ x + gap ≤ y ∧
    (afterCut → b - a ≤ exp (x + d)) ∧ (¬afterCut → a ≤ exp (x + d))

lemma GapRule.close {p d gap : ℝ} {G : Prop} (h : GapRule p G d gap)
    (hp : 0 ≤ p ∧ p ≤ 1) :
    |p - if G then (1:ℝ) else 0| ≤ exp (2*d - gap) := by
  obtain ⟨a,b,x,y,hpab,hb,hg,hafter,hbefore⟩ := h.separated
  have he : exp (2*d - (y-x)) ≤ exp (2*d - gap) := Real.exp_le_exp.mpr (by linarith)
  by_cases hG : G
  · rw [if_pos hG, abs_of_nonpos (sub_nonpos.mpr hp.2)]
    have hd := Envelope.decodes (hafter hG) hb
    rw [hpab]
    linarith
  · rw [if_neg hG, sub_zero, abs_of_nonneg hp.1, hpab]
    exact (Envelope.unlikely (hbefore hG) hb).trans he

namespace Law

variable {α β : Type*} [Fintype α]

lemma miss_control (q : Law α) (label : α → β) (G E : α → Prop) (d gap : ℝ)
    (h : ∀ i, ¬ E i → GapRule (q.hit label (label i)) (G i) d gap) :
    q.miss label G ≤ q.chance E + exp (2*d - gap) := by
  have hm : ∀ i, |q.hit label (label i) - if G i then (1:ℝ) else 0| ≤
      (if E i then (1:ℝ) else 0) + exp (2*d - gap) := by
    intro i
    by_cases he : E i
    · have hb := q.hit_bounds label (label i)
      rw [if_pos he, abs_le]
      split <;> constructor <;> linarith [hb.1, hb.2, exp_pos (2*d - gap)]
    · rw [if_neg he, zero_add]
      exact (h i he).close (q.hit_bounds label (label i))
  have h' := q.le hm
  rw [q.add, q.const] at h'
  exact h'

end Law

end CriticalReadout
end

/-! ### ReadPrefix -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! The record gap at a deterministic cut controls optimal exact
decoding, with an exceptional set depending on both arguments. -/

open Real Filter Topology

namespace Channel

variable {α β γ : Type*} [Fintype α] [Fintype β]

def exceptional (c : Channel α β) (E : β → α → Prop) :=
  c.out.avg fun y => (c.post y).chance (E y)

lemma gap_control (c : Channel α β) (label : α → γ) (G : α → Prop)
    (E : β → α → Prop) (d gap : ℝ)
    (h : ∀ y i, ¬E y i → GapRule ((c.post y).hit label (label i)) (G i) d gap) :
    c.error label G ≤ c.exceptional E + exp (2*d-gap) := by
  have hi := c.out.le fun y => (c.post y).miss_control label G (E y) d gap (h y)
  rw [c.out.add, c.out.const] at hi
  exact hi

variable {A B Γ : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]

theorem prefix_limit (c : ∀ n, Channel (A n) (B n)) (label : ∀ n, A n → Γ n)
    (G : ∀ n, A n → Prop) (E : ∀ n, B n → A n → Prop) (decision : ∀ n, B n → Γ n)
    (d gap : ℕ → ℝ) {p : ℝ}
    (hd : ∀ n, (c n).optimal (label n) (decision n))
    (hstep : ∀ n y i, ¬E n y i →
      GapRule (((c n).post y).hit (label n) (label n i)) (G n i) (d n) (gap n))
    (hG : Tendsto (fun n => (c n).event (G n)) atTop (𝓝 p))
    (he : Tendsto (fun n => (c n).exceptional (E n)) atTop (𝓝 0))
    (hg : Tendsto (fun n => gap n - 2*d n) atTop atTop) :
    Tendsto (fun n => (c n).success (label n) (decision n)) atTop (𝓝 p) := by
  have h0 : Tendsto (fun n => exp (2*d n - gap n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)
  apply decoding_limit c label G decision hd hG
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ atTop (𝓝 0) from ?_)
    (fun n => (c n).out.nonneg_avg fun y =>
      ((c n).post y).nonneg_avg fun _ => abs_nonneg _)
    (fun n => (c n).gap_control (label n) (G n) (E n) (d n) (gap n) (hstep n))
  simpa only [add_zero] using he.add h0

end Channel

end CriticalReadout
end
