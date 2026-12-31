import LocalTest.Partitions

/-! # Conditional tests and the cost of a rare first child -/

noncomputable section
open Finset Real
namespace LocalTest

section Outside

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

/-- A competitor is charged in full inside the first child or on
the exceptional set. The two need not be disjoint. -/
theorem outside {P V B : Finset X} (hp : P.Nonempty) (hv : V ⊆ P) (hb : B ⊆ P)
    (E : Finset Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hr : ∀ y ∈ P, y ∉ V → y ∉ B → T.hit y E ≤ δ) :
    T.accept P E ≤ (T.mass V / T.mass P + δ) + T.mass B / T.mass P := by
  classical
  have hl (y : X) (hy : y ∈ P) :
      T.w y * T.hit y E ≤ ((if y ∈ V then T.w y else 0) + T.w y * δ) +
        (if y ∈ B then T.w y else 0) := by
    have hw := (T.pos y).le
    have hd := mul_nonneg hw hδ
    have ht := mul_le_mul_of_nonneg_left (T.hit_le_one y E) hw
    by_cases hi : y ∈ V
    · rw [if_pos hi]
      split <;> linarith
    · rw [if_neg hi]
      by_cases hm : y ∈ B
      · rw [if_pos hm]
        linarith
      · rw [if_neg hm, zero_add, add_zero]
        exact mul_le_mul_of_nonneg_left (hr y hy hi hm) hw
  have hs := sum_le_sum hl
  rw [← T.accept_sum hp, sum_add_distrib, sum_add_distrib, ← sum_filter,
    ← sum_filter, filter_mem_eq_inter, filter_mem_eq_inter, inter_eq_right.mpr hv,
    inter_eq_right.mpr hb, ← sum_mul] at hs
  apply le_of_mul_le_mul_left _ (T.mass_pos hp)
  rw [mul_add, mul_add, mul_div_cancel₀ _ (T.mass_pos hp).ne',
    mul_div_cancel₀ _ (T.mass_pos hp).ne']
  exact hs

end Table

end Outside

section Rare

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

/-- The near-pair cost uses a second sample from the original
parent P. The first sample has its original, unnormalized weight. -/
def boundary (P V : Finset X) (k : ℝ) (bad : X → Finset X) :=
  ∑ x ∈ V, T.w x * (exp (k/2) * (T.mass (bad x) / T.mass P))

theorem rare {P V : Finset X} {U : Finset (Finset X)} (hv : V.Nonempty)
    (h : V ⊆ P) (r : Split V U)
    {b k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (base : exp (k/2) * (T.mass V / T.mass P + δ) ≤ (b/4) * k)
    (bad : X → Finset X) (hb : ∀ x ∈ V, bad x ⊆ P)
    (tests : ∀ R ∈ U, ∀ x ∈ R, ∃ E : Finset Y, (∀ y ∈ R, b ≤ T.hit y E) ∧
      ∀ y ∈ P, y ∉ V → y ∉ bad x → T.hit y E ≤ δ) :
    (b/4) * (T.mass V * k) ≤ (∑ R ∈ U, T.gain P R) + T.boundary P V k bad := by
  have hp := hv.mono h
  have hu (R : Finset X) (hr : R ∈ U) :
      (b/4) * (T.mass R * k) ≤ T.gain P R + T.boundary P R k bad := by
    have hs := (r.sub R hr).trans h
    have hn := r.ne R hr
    rw [T.gain_eq P hn, show b/4 * (T.mass R * k) = T.mass R * (b/4 * k) by ring]
    unfold mass boundary
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨E, ha, he⟩ := tests R hr x hx
    have hl := T.accepted hn E ha
    have hh := T.outside hp h (hb x (r.sub R hr hx)) E hδ he
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (T.point hn hs hk base E hl hh) (T.pos x).le
  have ht := sum_le_sum hu
  rw [← mul_sum, ← sum_mul, T.mass_sum r, sum_add_distrib] at ht
  unfold boundary at ht ⊢
  rw [r.sum] at ht
  exact ht

end Table

end Rare

section Charge

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)

variable {P V : Finset X}

/-- The same scalar inequality bounds surprise after truncation. -/
theorem ticket_le (hv : V.Nonempty) (h : V ⊆ P) (z : ℝ) :
    T.ticket P V ≤ z * T.mass V + exp (-z) * T.mass P - T.mass V := by
  have hn := T.mass_pos hv
  have hp := T.mass_pos (hv.mono h)
  unfold ticket
  linarith only [tilt_point hn.le hp.le (fun _ => hp) (-z)]

theorem largest (hv : V.Nonempty) (h : V ⊆ P) :
    T.ticket P V ≤ T.mass P - T.mass V := by
  simpa using T.ticket_le hv h 0

theorem refinement_bound {U : Finset (Finset X)}
    (hp : P.Nonempty) (h : Split P U) {z : ℝ} (hc : (U.card : ℝ) ≤ exp z) :
    ∑ V ∈ U, T.ticket P V ≤ z * T.mass P := by
  have hs := sum_le_sum (s := U) fun V hV => T.ticket_le (h.ne V hV) (h.sub V hV) z
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, T.mass_sum h, sum_const,
    nsmul_eq_mul] at hs
  have hr := mul_le_mul_of_nonneg_right hc (mul_nonneg (exp_pos (-z)).le (T.mass_pos hp).le)
  rw [← mul_assoc (exp z), ← exp_add, add_neg_cancel, exp_zero, one_mul] at hr
  linarith only [hs, hr]

/-- The precision cap K and the entropy cutoff t can be chosen
independently. This saves the factor t in the error per child. -/
theorem capped {k K t : ℝ} (hv : V.Nonempty) (h : V ⊆ P)
    (hk : 0 ≤ k) (hK : 0 < K) (ht : K ≤ t)
    (choice : log (T.mass P) - log (T.mass V) ≤ k ∨ k = K) :
    T.ticket P V ≤ (t / K) * (T.mass V * k) + exp (-t) * T.mass P := by
  have hm := T.mass_pos hv
  rcases choice with he | he
  · have h1 := (le_div_iff₀ hK).mpr (show 1 * K ≤ t by simpa using ht)
    have hp := mul_nonneg (exp_pos (-t)).le (T.mass_pos (hv.mono h)).le
    exact (mul_le_mul_of_nonneg_left he hm.le).trans
      ((le_mul_of_one_le_left (mul_nonneg hm.le hk) h1).trans (le_add_of_nonneg_right hp))
  · subst k
    rw [mul_comm (T.mass V) K, ← mul_assoc, div_mul_cancel₀ _ hK.ne']
    exact (T.ticket_le hv h t).trans (sub_le_self _ hm.le)

end Table

end Charge

section Rules

/-- K caps the jump. t is the independent entropy cutoff. A bounds
the log of the number of terminal descendants per unit of k. -/
structure Rates where
  b : ℝ
  K : ℝ
  t : ℝ
  A : ℝ
  ordinary : ℝ
  success : 0 < b
  capacity : 0 < K
  cutoff : K ≤ t
  arity : 0 ≤ A
  floor : 0 ≤ ordinary

def Rates.price (c : Rates) := (c.t / c.K + c.A) / (c.b/4)

theorem Rates.price_nn (c : Rates) : 0 ≤ c.price :=
  div_nonneg (add_nonneg (div_nonneg (c.capacity.le.trans c.cutoff) c.capacity.le) c.arity)
    (div_nonneg c.success.le (by norm_num))

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y) (c : Rates)

/-- A first child is either left intact or subjected to a test-based
refinement. The record of the test names both the exact exceptional
competitors and the cells to which the positive acceptance applies. -/
inductive Move (P leader V : Finset X) (U : Finset (Finset X)) (error : ℝ) : Prop
  | stay (one : U = {V}) (zero : error = 0)
      (simple : V = leader ∨ log (T.mass P) - log (T.mass V) ≤ c.ordinary)
  | jump (proper : V ≠ P) (k δ : ℝ) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
      (cover : log (T.mass P) - log (T.mass V) ≤ k ∨ k = c.K)
      (count : (U.card : ℝ) ≤ exp (c.A * k))
      (small : exp (k/2) * (T.mass V / T.mass P + δ) ≤ (c.b/4) * k)
      (bad : X → Finset X) (inside : ∀ x ∈ V, bad x ⊆ P)
      (tests : ∀ R ∈ U, ∀ x ∈ R, ∃ E : Finset Y, (∀ y ∈ R, c.b ≤ T.hit y E) ∧
        ∀ y ∈ P, y ∉ V → y ∉ bad x → T.hit y E ≤ δ)
      (debit : error = T.boundary P V k bad)

structure Decision (P : Finset X) where
  first : Finset (Finset X)
  leader : Finset X
  cells : Finset X → Finset (Finset X)
  error : Finset X → ℝ
  initial : Split P first
  member : leader ∈ first
  next : ∀ V ∈ first, Split V (cells V)
  action : ∀ V ∈ first, T.Move c P leader V (cells V) (error V)

end Table

end Rules

section Precision

/-- The step spacing a, arity B, boundary constant C and success b
are fixed. k₀ is a fixed initial precision. K is available precision
and t is any real cutoff at least K. The tests are expressed in nats. -/
structure Precision where
  a : ℕ
  B : ℝ
  C : ℝ
  b : ℝ
  k₀ : ℕ
  K : ℕ
  t : ℝ
  arity : 0 ≤ B
  boundary : 0 ≤ C
  positive : 0 < b
  start : 2 ≤ k₀
  available : k₀ ≤ K
  cutoff : (K : ℝ) ≤ t
  width : 0 < a
  budget : 8 ≤ b * k₀
  absorb : 1 + 16*C ≤ exp ((k₀ : ℝ)/2)
  spacing : ∀ k : ℕ, k₀ ≤ k → k ≤ K →
    1 / (2:ℝ)^(a*k) ≤ exp (-(k : ℝ))/2

namespace Precision

variable (p : Precision)

def rates : Rates where
  b := p.b
  K := p.K
  t := p.t
  A := p.a * p.B
  ordinary := p.k₀
  success := p.positive
  capacity := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (p.start.trans p.available)
  cutoff := p.cutoff
  arity := mul_nonneg (Nat.cast_nonneg _) p.arity
  floor := Nat.cast_nonneg _

def reach := p.a * p.k₀

def length (k : ℕ) := p.a * k - 1

theorem steps {k : ℕ} (hk : p.k₀ ≤ k) : 1 + p.length k = p.a*k := by
  have h := Nat.mul_pos p.width (show 0 < k from lt_of_lt_of_le
    (by decide : 0 < 2) (p.start.trans hk))
  unfold length
  omega

theorem false_rate : exp (-(2 * (p.k₀ : ℝ))) ≤ p.b/2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (2 * (p.k₀ : ℝ))) p.positive.le
  linarith only [h, p.positive, p.budget]

theorem margin {q k : ℝ} (hk : (p.k₀ : ℝ) ≤ k) (hq : q ≤ exp (1-k)) :
    exp (k/2) * (q + exp (-(2*k))) ≤ (p.b/4)*k := by
  have h2 : (2 : ℝ) ≤ k := le_trans (by exact_mod_cast p.start) hk
  have h1 := mul_le_mul_of_nonneg_left hq (exp_pos (k/2)).le
  rw [← exp_add] at h1
  have hu := h1.trans (exp_le_one_iff.mpr (by linarith only [h2]))
  have hv := exp_le_one_iff.mpr (show k/2 + -(2*k) ≤ 0 by linarith only [h2])
  rw [exp_add] at hv
  linarith only [hu, hv, p.budget, mul_le_mul_of_nonneg_left hk p.positive.le]

end Precision

end Precision

section Arity

namespace Levels

variable {X : Type*} (L : Levels X) (p : Precision) {j : ℕ} {P : Finset X}

theorem front_count (arity : ∀ ⦃i Q⦄, L.node i Q → ((L.front i 1 Q).card : ℝ) ≤ p.B)
    (h : L.node j P) (n : ℕ) : ((L.front j n P).card : ℝ) ≤ exp (n*p.B) := by
  induction n generalizing j P with
  | zero => simp [L.init h]
  | succ n ih =>
    have he := L.roll h n (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at he
    rw [← he]
    have hs := sum_le_sum fun V hv => ih (L.child h 1 V hv)
    rw [sum_const, nsmul_eq_mul] at hs
    apply hs.trans
    rw [Nat.cast_succ, add_mul, one_mul, exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left ((arity h).trans
      (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp p.B))) (exp_pos _).le

theorem jump_count (arity : ∀ ⦃i Q⦄, L.node i Q → ((L.front i 1 Q).card : ℝ) ≤ p.B)
    (h : L.node j P) (k : ℕ) :
    ((L.front j (p.length k) P).card : ℝ) ≤ exp (p.rates.A * k) := by
  refine (L.front_count p arity h _).trans (exp_le_exp.mpr ?_)
  have hn : (p.length k : ℝ) ≤ (p.a:ℝ) * k := by
    exact_mod_cast Nat.sub_le (p.a*k) 1
  change _ ≤ (p.a:ℝ) * p.B * k
  rw [mul_right_comm (p.a:ℝ)]
  exact mul_le_mul_of_nonneg_right hn p.arity

end Levels

end Arity

end LocalTest
end
