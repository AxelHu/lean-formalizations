import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Log scores, finite channels and the two entropy identities -/

noncomputable section
open Finset Real
namespace LocalTest

section Score

/-- The elementary tilted log inequality, allowing zero mass wherever
it is permitted by absolute continuity. All logarithms are natural. -/
theorem tilt_point {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hac : 0 < u → 0 < v) (z : ℝ) :
    z * u + u - exp z * v ≤ u * (log u - log v) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    simpa using mul_nonneg (exp_pos z).le hv
  have hq := hac h
  have he := log_le_sub_one_of_pos (div_pos (mul_pos (exp_pos z) hq) h)
  rw [log_div (mul_pos (exp_pos z) hq).ne' h.ne',
    log_mul (exp_pos z).ne' hq.ne', log_exp] at he
  have hmul := mul_le_mul_of_nonneg_right he h.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at hmul
  linarith only [hmul]

variable {Y : Type*} [Fintype Y]

def divergence (p q : Y → ℝ) :=
  ∑ y, p y * (log (p y) - log (q y))

theorem test_lower {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hac : ∀ y, 0 < p y → 0 < q y)
    (hpsum : ∑ y, p y = 1) (hqsum : ∑ y, q y = 1)
    (E : Finset Y) (z : ℝ) :
    z * (∑ y ∈ E, p y) - (exp z - 1) * (∑ y ∈ E, q y) ≤ divergence p q := by
  classical
  have h (y : Y) :
      (if y ∈ E then z * p y - (exp z - 1) * q y else 0) + p y - q y ≤
        p y * (log (p y) - log (q y)) := by
    by_cases e : y ∈ E
    · rw [if_pos e]
      linarith only [tilt_point (hp y) (hq y) (hac y) z]
    · rw [if_neg e]
      simpa using tilt_point (hp y) (hq y) (hac y) 0
  have hs := sum_le_sum (s := univ) fun y _ => h y
  rw [sum_sub_distrib, sum_add_distrib, hpsum, hqsum, add_sub_cancel_right,
    ← sum_filter, filter_mem_eq_inter, univ_inter, sum_sub_distrib,
    ← mul_sum, ← mul_sum] at hs
  exact hs

theorem divergence_nonneg {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hac : ∀ y, 0 < p y → 0 < q y)
    (hpsum : ∑ y, p y = 1) (hqsum : ∑ y, q y = 1) :
    0 ≤ divergence p q := by
  simpa using test_lower hp hq hac hpsum hqsum ∅ 0

end Score

section Rows

/-- The input weights may be unnormalized. The law of a cell is
the mixture over that cell, including all positive-mass input rows. -/
structure Table (X Y : Type*) [Fintype Y] where
  w : X → ℝ
  pos : ∀ x, 0 < w x
  read : X → Y → ℝ
  nonneg : ∀ x y, 0 ≤ read x y
  norm : ∀ x, ∑ y, read x y = 1

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

def mass (P : Finset X) : ℝ := ∑ x ∈ P, T.w x

def col (P : Finset X) (y : Y) : ℝ := ∑ x ∈ P, T.w x * T.read x y

def law (P : Finset X) (y : Y) : ℝ := T.col P y / T.mass P

theorem mass_pos {P : Finset X} (hP : P.Nonempty) : 0 < T.mass P :=
  sum_pos (fun x _ => T.pos x) hP

theorem col_nonneg (P : Finset X) (y : Y) : 0 ≤ T.col P y :=
  sum_nonneg fun x _ => mul_nonneg (T.pos x).le (T.nonneg x y)

theorem mass_mono {R P : Finset X} (h : R ⊆ P) : T.mass R ≤ T.mass P :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => (T.pos x).le

theorem col_mono {R P : Finset X} (h : R ⊆ P) (y : Y) : T.col R y ≤ T.col P y :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => mul_nonneg (T.pos x).le (T.nonneg x y)

theorem sum_col (P : Finset X) : ∑ y, T.col P y = T.mass P := by
  unfold col mass
  rw [sum_comm]
  simp only [← mul_sum, T.norm, mul_one]

theorem law_nn {P : Finset X} (hP : P.Nonempty) (y : Y) : 0 ≤ T.law P y :=
  div_nonneg (T.col_nonneg P y) (T.mass_pos hP).le

theorem law_norm {P : Finset X} (hP : P.Nonempty) : ∑ y, T.law P y = 1 := by
  simp only [law, div_eq_mul_inv, ← sum_mul, T.sum_col, mul_inv_cancel₀ (T.mass_pos hP).ne']

theorem law_ac {R P : Finset X} (hR : R.Nonempty) (h : R ⊆ P) :
    ∀ y, 0 < T.law R y → 0 < T.law P y := by
  intro y hy
  have hm := T.mass_pos hR
  have he := (lt_div_iff₀ hm).mp hy
  rw [zero_mul] at he
  exact div_pos (he.trans_le (T.col_mono h y)) (hm.trans_le (T.mass_mono h))

theorem law_weight {P : Finset X} (hP : P.Nonempty) (y : Y) :
    T.mass P * T.law P y = T.col P y := by
  rw [law, mul_div_cancel₀ _ (T.mass_pos hP).ne']

end Table

end Rows

section Value

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

/-- Weighted surprise and weighted entropy of the remaining input. -/
def ticket (P R : Finset X) := T.mass R * (log (T.mass P) - log (T.mass R))

def H (P : Finset X) := ∑ x ∈ P, T.w x * (log (T.mass P) - log (T.w x))

/-- Log score for observations from R evaluated with the law at P. -/
def cross (P R : Finset X) := ∑ y, T.col R y * log (T.law P y)

def gain (P R : Finset X) := T.cross R R - T.cross P R

def I (P : Finset X) := (∑ x ∈ P, T.cross {x} {x}) - T.cross P P

theorem gain_eq {R : Finset X} (P) (hR : R.Nonempty) :
    T.gain P R = T.mass R * divergence (T.law R) (T.law P) := by
  rw [gain, cross, cross, ← sum_sub_distrib, divergence, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, law_weight T hR, mul_sub]

theorem gain_nn {P R : Finset X} (hR : R.Nonempty) (h : R ⊆ P) :
    0 ≤ T.gain P R := by
  have hp := hR.mono h
  rw [T.gain_eq P hR]
  exact mul_nonneg (T.mass_pos hR).le
    (divergence_nonneg (T.law_nn hR) (T.law_nn hp)
      (T.law_ac hR h) (T.law_norm hR) (T.law_norm hp))

theorem ticket_add (P R : Finset X) :
    T.ticket P R + T.H R =
      ∑ x ∈ R, T.w x * (log (T.mass P) - log (T.w x)) := by
  unfold ticket H mass
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem gain_add (P R : Finset X) :
    T.gain P R + T.I R = (∑ x ∈ R, T.cross {x} {x}) - T.cross P R := by
  rw [gain, I]
  ring

theorem terminal (x : X) : T.H {x} = 0 ∧ T.I {x} = 0 := by
  simp [H, I, mass]

end Table

end Value

section Split

variable {X : Type*}

/-- Only the linear summation identity of a partition is used.
This formulation applies again after a different refinement in
each first child. -/
structure Split (P : Finset X) (U : Finset (Finset X)) : Prop where
  sub : ∀ V ∈ U, V ⊆ P
  ne : ∀ V ∈ U, V.Nonempty
  sum : ∀ f : X → ℝ, ∑ V ∈ U, ∑ x ∈ V, f x = ∑ x ∈ P, f x

namespace Split
variable {P : Finset X} {U : Finset (Finset X)}

theorem of_cover [DecidableEq X] (hu : U.biUnion id = P)
    (hd : (↑U : Set (Finset X)).PairwiseDisjoint id)
    (hn : ∀ V ∈ U, V.Nonempty) : Split P U := by
  subst P
  refine ⟨?_, hn, fun f => (Finset.sum_biUnion hd).symm⟩
  intro V hV x hx
  exact mem_biUnion.mpr ⟨V, hV, hx⟩

theorem trivial (hP : P.Nonempty) : Split P {P} := by
  refine ⟨?_, ?_, fun f => sum_singleton _ _⟩
  · intro V h
    exact (mem_singleton.mp h) ▸ Subset.rfl
  · intro V h
    simpa only [mem_singleton.mp h] using hP

variable {U' : Finset X → Finset (Finset X)}

theorem refine (h : Split P U) (g : ∀ V ∈ U, Split V (U' V)) (f : X → ℝ) :
    ∑ V ∈ U, ∑ R ∈ U' V, ∑ x ∈ R, f x = ∑ x ∈ P, f x :=
  (sum_congr rfl fun V hV => (g V hV).sum f).trans (h.sum f)

end Split

end Split

section Chain

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

variable {P : Finset X} {U : Finset (Finset X)}

theorem mass_sum (h : Split P U) : ∑ R ∈ U, T.mass R = T.mass P :=
  h.sum T.w

theorem cross_sum (h : Split P U) (Q : Finset X) :
    ∑ R ∈ U, T.cross Q R = T.cross Q P := by
  unfold cross
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul]
  exact congrArg (· * log (T.law Q y)) (h.sum (fun x => T.w x * T.read x y))

theorem entropy_chain (h : Split P U) :
    ∑ R ∈ U, (T.ticket P R + T.H R) = T.H P := by
  simp only [T.ticket_add]
  exact h.sum _

theorem gain_chain (h : Split P U) (Q : Finset X) :
    ∑ R ∈ U, (T.gain Q R + T.I R) = T.gain Q P + T.I P := by
  simp only [T.gain_add, sum_sub_distrib, T.cross_sum h, h.sum]

theorem information_chain (h : Split P U) :
    ∑ R ∈ U, (T.gain P R + T.I R) = T.I P := by
  rw [T.gain_chain h, gain, sub_self, zero_add]

variable {cells : Finset X → Finset (Finset X)}

/-- Entropy accounts for entering each first child separately from
the cost of its own refinement. -/
theorem jump_entropy (h : Split P U) (r : ∀ V ∈ U, Split V (cells V)) :
    ∑ V ∈ U, (T.ticket P V + ∑ R ∈ cells V, (T.ticket V R + T.H R)) = T.H P := by
  refine Eq.trans (sum_congr rfl ?_) (T.entropy_chain h)
  intro V hV
  rw [T.entropy_chain (r V hV)]

/-- The information must instead be taken relative to the original
parent, even if the depths differ from child to child. -/
theorem jump_information (h : Split P U) (r : ∀ V ∈ U, Split V (cells V)) :
    ∑ V ∈ U, ∑ R ∈ cells V, (T.gain P R + T.I R) = T.I P := by
  refine Eq.trans (sum_congr rfl ?_) (T.information_chain h)
  intro V hV
  exact T.gain_chain (r V hV) P

end Table

end Chain

section Events

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

def hit (x : X) (E : Finset Y) := ∑ y ∈ E, T.read x y

def accept (P : Finset X) (E : Finset Y) := ∑ y ∈ E, T.law P y

theorem hit_le_one (x : X) (E : Finset Y) : T.hit x E ≤ 1 := by
  rw [← T.norm x]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ E) fun y _ _ => T.nonneg x y

theorem accept_sum {P : Finset X} (hp : P.Nonempty) (E : Finset Y) :
    T.mass P * T.accept P E = ∑ x ∈ P, T.w x * T.hit x E := by
  unfold accept hit
  rw [mul_sum]
  simp only [T.law_weight hp, col, mul_sum]
  rw [sum_comm]

theorem accepted {R : Finset X} (hr : R.Nonempty) (E : Finset Y)
    {b : ℝ} (hh : ∀ x ∈ R, b ≤ T.hit x E) : b ≤ T.accept R E := by
  apply le_of_mul_le_mul_left _ (T.mass_pos hr)
  rw [T.accept_sum hr E, mass, sum_mul]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hh x hx) (T.pos x).le

theorem rejected {P : Finset X} (hp : P.Nonempty) (E : Finset Y)
    {b : ℝ} (hh : ∀ x ∈ P, T.hit x E ≤ b) : T.accept P E ≤ b := by
  apply le_of_mul_le_mul_left _ (T.mass_pos hp)
  rw [T.accept_sum hp E, mass, sum_mul]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hh x hx) (T.pos x).le

theorem test {P R : Finset X} (hr : R.Nonempty) (h : R ⊆ P) (E : Finset Y) (z : ℝ) :
    T.mass R * (z * T.accept R E - (exp z - 1) * T.accept P E) ≤ T.gain P R := by
  have hp := hr.mono h
  rw [T.gain_eq P hr]
  exact mul_le_mul_of_nonneg_left
    (test_lower (T.law_nn hr) (T.law_nn hp) (T.law_ac hr h)
      (T.law_norm hr) (T.law_norm hp) E z) (T.mass_pos hr).le

end Table

end Events

section Tilt

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

theorem accept_nn {P : Finset X} (hp : P.Nonempty) (E : Finset Y) :
    0 ≤ T.accept P E :=
  sum_nonneg fun y _ => T.law_nn hp y

/-- At any one point of the terminal cell, use that point's test.
The divergence on the left after rearrangement is the same across
the whole cell, even when the exceptional costs vary. -/
theorem point {P R : Finset X} (hr : R.Nonempty) (h : R ⊆ P)
    {b k base extra : ℝ} (hk : 0 ≤ k)
    (hb : exp (k/2) * base ≤ (b/4) * k)
    (E : Finset Y) (accepts : b ≤ T.accept R E)
    (rejects : T.accept P E ≤ base + extra) :
    b/4 * k ≤ divergence (T.law R) (T.law P) + exp (k/2) * extra := by
  have hp := hr.mono h
  have htest := T.test hr h E (k/2)
  rw [T.gain_eq P hr] at htest
  have hd := le_of_mul_le_mul_left htest (T.mass_pos hr)
  have hl := mul_le_mul_of_nonneg_left accepts (div_nonneg hk (by norm_num : (0:ℝ) ≤ 2))
  have hu := mul_le_mul_of_nonneg_left rejects (exp_pos (k/2)).le
  linarith only [hl, hu, hd, hb, T.accept_nn hp E]

end Table

end Tilt

section Contrast

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

variable {P R S : Finset X}

theorem accept_le_one (hp : P.Nonempty) (E : Finset Y) :
    T.accept P E ≤ 1 := by
  rw [← T.law_norm hp]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ E) fun y _ _ => T.law_nn hp y

theorem accept_compl [DecidableEq Y] (hp : P.Nonempty) (E : Finset Y) :
    T.accept P Eᶜ = 1 - T.accept P E := by
  rw [eq_sub_iff_add_eq, add_comm, accept, accept, sum_add_sum_compl, T.law_norm hp]

theorem log_step {t : ℝ} (ht : 0 ≤ t) : t - t^2 ≤ log (1+t) := by
  have h : 0 < 1+t := by linarith
  have he := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at he
  have hi : (1+t)⁻¹ ≤ 1 - t + t^2 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [show 0 ≤ t^3 by positivity]
  linarith

theorem difference (hr : R.Nonempty) (h : R ⊆ P) (E : Finset Y)
    {t : ℝ} (ht : 0 ≤ t) :
    t * (T.accept R E - T.accept P E) ≤ divergence (T.law R) (T.law P) + t^2 := by
  have hh := T.test hr h E (log (1+t))
  rw [T.gain_eq P hr, exp_log (by linarith : 0 < 1+t)] at hh
  have hx := le_of_mul_le_mul_left hh (T.mass_pos hr)
  have h1 := mul_le_mul_of_nonneg_right (log_step ht) (T.accept_nn hr E)
  have h2 := mul_le_mul_of_nonneg_left (T.accept_le_one hr E) (sq_nonneg t)
  linarith only [hx, h1, h2]

theorem contrast (hr : R.Nonempty) (h : R ⊆ P) (hs : S.Nonempty) (g : S ⊆ P)
    (E : Finset Y) {b : ℝ} (hb : 0 ≤ b) (gap : b ≤ T.accept R E - T.accept S E) :
    b^2 ≤ 8 * (divergence (T.law R) (T.law P) + divergence (T.law S) (T.law P)) := by
  classical
  have ht : 0 ≤ b/4 := by positivity
  have hl := T.difference hr h E ht
  have hu := T.difference hs g Eᶜ ht
  rw [T.accept_compl hs, T.accept_compl (hs.mono g)] at hu
  linarith only [hl, hu, mul_le_mul_of_nonneg_left gap ht]

end Table

end Contrast

end LocalTest
end
