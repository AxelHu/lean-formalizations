import LocalTest.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Uniform parameters and the finite observation theorem in bits -/

noncomputable section
open Finset Real
namespace LocalTest

section Parameters

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

theorem log_two_le_one : log 2 ≤ 1 := by
  linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

/-- The data independent of the experiment, of the last precision
and of the truncation. The proof uses just positivity of the rates. -/
structure Parameters where
  D : ℕ
  b : ℝ
  γ : ℝ
  τ : ℝ
  first : ℕ
  success : 0 < b
  decay : 0 < γ
  gap : 0 < τ

namespace Parameters

variable (u : Parameters)

def B : ℝ := (u.D^3 : ℕ)
def C : ℝ := 8 * u.B

theorem B_nn : 0 ≤ u.B := Nat.cast_nonneg _
theorem C_nn : 0 ≤ u.C := mul_nonneg (by norm_num) u.B_nn

def a : ℕ := ⌈max (2 / log 2) (max (2 / (u.γ * log 2)) (2 / (u.τ * log 2)))⌉₊

theorem width :
    2 ≤ (u.a:ℝ) * log 2 ∧ 2 ≤ (u.a:ℝ) * (u.γ * log 2) ∧
    2 ≤ (u.a:ℝ) * (u.τ * log 2) := by
  have h : max (2 / log 2) (max (2 / (u.γ * log 2)) (2 / (u.τ * log 2))) ≤ (u.a:ℝ) :=
    Nat.le_ceil _
  rw [max_le_iff,max_le_iff] at h
  exact ⟨(div_le_iff₀ log_two_pos).mp h.1,
    (div_le_iff₀ (mul_pos u.decay log_two_pos)).mp h.2.1,
    (div_le_iff₀ (mul_pos u.gap log_two_pos)).mp h.2.2⟩

theorem a_pos : 0 < u.a := by
  by_contra! h
  have h1 := u.width.1
  rw [Nat.eq_zero_of_le_zero h] at h1
  norm_num at h1

def k₀ := max (max 2 u.first) ⌈max (8/u.b) (32*u.C)⌉₊

theorem start : 2 ≤ u.k₀ := (le_max_left _ _).trans (le_max_left _ _)

theorem enough : u.first ≤ u.k₀ := (le_max_right _ _).trans (le_max_left _ _)

theorem initial : 8 ≤ u.b * u.k₀ ∧ 1 + 16*u.C ≤ exp ((u.k₀:ℝ)/2) := by
  have h : max (8/u.b) (32*u.C) ≤ (u.k₀:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [max_le_iff] at h
  constructor
  · rw [mul_comm]
    exact (div_le_iff₀ u.success).mp h.1
  · linarith only [h.2,add_one_le_exp ((u.k₀:ℝ)/2)]

def threshold := u.a * u.k₀

theorem threshold_pos : 0 < u.threshold :=
  Nat.mul_pos u.a_pos (lt_of_lt_of_le (by decide : 0 < 2) u.start)

end Parameters

end Parameters

section Window

namespace Parameters

variable (u : Parameters)
    {L k : ℕ} {t : ℝ}

theorem compressed {c : ℝ} (hc : 2 ≤ (u.a:ℝ) * (c * log 2)) (k : ℕ) :
    (2:ℝ) ^ (-(c * ((u.a*k : ℕ) : ℝ))) ≤ exp (-(2*(k:ℝ))) := by
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2),exp_le_exp,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem slow (hk : u.k₀ ≤ k) : exp (-(2*(k:ℝ))) ≤ exp (-(k:ℝ))/2 := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast u.start.trans hk
  conv_rhs => rw [← exp_log (by norm_num : (0:ℝ) < 2), ← exp_sub]
  rw [exp_le_exp]
  linarith only [log_two_le_one,h]

theorem spacing (hk : u.k₀ ≤ k) : 1 / (2:ℝ)^(u.a*k) ≤ exp (-(k:ℝ))/2 := by
  have he := u.compressed (c := 1) (by rw [one_mul]; exact u.width.1) k
  rw [one_mul, rpow_neg (by norm_num : (0:ℝ) ≤ 2), rpow_natCast] at he
  rw [one_div]
  exact he.trans (u.slow hk)

theorem available (hl : u.threshold ≤ L) : u.k₀ ≤ L / u.a := by
  rw [Nat.le_div_iff_mul_le u.a_pos,mul_comm]
  exact hl

def precision (hl : u.threshold ≤ L) (ht : (L:ℝ) ≤ t) : Precision where
  a := u.a
  B := u.B
  C := u.C
  b := u.b
  k₀ := u.k₀
  K := L / u.a
  t := t
  arity := u.B_nn
  boundary := u.C_nn
  positive := u.success
  start := u.start
  available := u.available hl
  cutoff := (Nat.cast_le.mpr (Nat.div_le_self L _)).trans ht
  width := u.a_pos
  budget := u.initial.1
  absorb := u.initial.2
  spacing := fun _ hk _ => u.spacing hk

theorem within (hk : u.k₀ ≤ k) (hk' : k ≤ L / u.a) :
    u.first ≤ u.a*k ∧ u.a*k ≤ L :=
  ⟨(u.enough.trans hk).trans (Nat.le_mul_of_pos_left _ u.a_pos),
    (Nat.mul_le_mul_left u.a hk').trans (Nat.mul_div_le L u.a)⟩

end Parameters

end Window

section Factor

namespace Parameters

variable (u : Parameters)
    {L k : ℕ} {t : ℝ}

def rate := (2 * u.a + (u.a:ℝ)*u.B) / (u.b/4)

def coeff := (1 + 16*u.C) * (16 / (u.b/2)^2)

def factor := u.rate + (1 + u.k₀ + u.rate) * u.coeff * u.threshold

theorem rate_nn : 0 ≤ u.rate := by
  have hb := u.B_nn
  have hu := u.success
  unfold rate
  positivity

theorem coeff_nn : 0 ≤ u.coeff := by
  have hc := u.C_nn
  unfold coeff
  positivity

theorem factor_nn : 0 ≤ u.factor := by
  have hr := u.rate_nn
  have hc := u.coeff_nn
  unfold factor
  positivity

theorem last (hl : u.threshold ≤ L) : (L:ℝ) ≤ 2*u.a*((L/u.a:ℕ):ℝ) := by
  have h : 2 ≤ L/u.a := u.start.trans (u.available hl)
  have hn := (Nat.lt_mul_div_succ L u.a_pos).le.trans
    (Nat.mul_le_mul_left u.a (show L/u.a + 1 ≤ 2*(L/u.a) by omega))
  rw [← mul_assoc,mul_comm u.a] at hn
  exact_mod_cast hn

theorem frac (hl : u.threshold ≤ L) (ht : (L:ℝ) ≤ t) : 1 ≤ t / L :=
  (one_le_div (by exact_mod_cast u.threshold_pos.trans_le hl)).mpr ht

theorem scale (hl : u.threshold ≤ L) (ht : (L:ℝ) ≤ t) :
    t / ((L/u.a:ℕ):ℝ) ≤ (2*u.a) * (t/L) := by
  have hK : (0:ℝ) < ((L/u.a:ℕ):ℝ) :=
    by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (u.start.trans (u.available hl)))
  have hL : (0:ℝ) < L := by exact_mod_cast u.threshold_pos.trans_le hl
  rw [div_le_iff₀ hK, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hL]
  linarith only [mul_le_mul_of_nonneg_left (u.last hl) (hL.le.trans ht)]

theorem price (hl : u.threshold ≤ L) (ht : (L:ℝ) ≤ t) :
    (u.precision hl ht).rates.price ≤ u.rate * (t/L) := by
  change (t / ((L/u.a:ℕ):ℝ) + (u.a:ℝ)*u.B) / (u.b/4) ≤ _
  unfold rate
  rw [div_mul_eq_mul_div,add_mul]
  apply div_le_div_of_nonneg_right _ (div_nonneg u.success.le (by norm_num))
  exact add_le_add (u.scale hl ht) (le_mul_of_one_le_right
    (mul_nonneg (Nat.cast_nonneg _) u.B_nn) (u.frac hl ht))

theorem factor_bound (hl : u.threshold ≤ L) (ht : (L:ℝ) ≤ t) :
    let p := u.precision hl ht
    p.rates.price + p.multiplier * p.cost * p.reach ≤ u.factor * (t/L) := by
  let p := u.precision hl ht
  have hm : p.multiplier ≤ (1 + u.k₀ + u.rate) * (t/L) := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (add_nonneg zero_le_one p.rates.floor) (u.frac hl ht)) (u.price hl ht)
  change p.rates.price + p.multiplier * u.coeff * u.threshold ≤ _
  unfold factor
  linarith only [u.price hl ht, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm u.coeff_nn) (Nat.cast_nonneg u.threshold : (0:ℝ) ≤ u.threshold)]

end Parameters

end Factor

section Annuli

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    (M : Frame X) (u : Parameters) {L : ℕ} {t : ℝ}


def testRange (L : ℕ) : Prop :=
  ∀ j < M.depth, ∀ x ∈ M.base, ∀ ℓ : ℕ, u.first ≤ ℓ → ℓ ≤ L →
    ∃ E : Finset Y,
      (∀ y ∈ M.base, M.d j x y ≤ 1/(2:ℝ)^ℓ → u.b ≤ T.hit y E) ∧
      (∀ y ∈ M.base, (2:ℝ)^(-(u.τ*ℓ)) ≤ M.d j x y → M.d j x y ≤ 1 →
        T.hit y E ≤ (2:ℝ)^(-(u.γ*ℓ)))

theorem all_tests (tests : T.testRange M u L) (hb : u.b ≤ 1)
    (hl : u.threshold ≤ L) (ht : (L:ℝ) ≤ t) :
    T.Annuli M (u.precision hl ht) := by
  intro j x hx k hk hk'
  by_cases h : j < M.depth
  · obtain ⟨h0,h1⟩ := u.within (L := L) hk hk'
    obtain ⟨E,ha,hr⟩ := tests j h x hx (u.a*k) h0 h1
    refine ⟨E,ha,?_⟩
    intro y hy he hs
    have gap := (u.compressed u.width.2.2 k).trans (u.slow hk)
    exact (hr y hy (gap.trans he) hs).trans (u.compressed u.width.2.1 k)
  refine ⟨univ,fun y _ _ => hb.trans (T.norm y).ge,?_⟩
  intro y hy he hs
  have hne : x ≠ y := by
    intro eq
    rw [eq,M.diag] at he
    exact (half_pos (exp_pos _)).not_ge he
  exact ((M.bound.choose_spec x hx y hy hne j (le_of_not_gt h)).not_ge hs).elim

def entropyBits := T.H M.base / log 2

def informationBits := T.I M.base / log 2

theorem bits_nn : 0 ≤ T.informationBits M :=
  div_nonneg (T.information_nn _) log_two_pos.le

theorem occupied_nn : 0 ≤ T.occupiedCost M :=
  sum_nonneg fun x _ => mul_nonneg (T.pos x).le (Nat.cast_nonneg _)

end Table

end Annuli

section Finite

namespace Parameters

variable (u : Parameters)
    {L k : ℕ} {t : ℝ}

def tail := 2*u.B / log 2

def constant := 1 + u.factor + u.tail

theorem tail_nn : 0 ≤ u.tail :=
  div_nonneg (mul_nonneg (by norm_num) u.B_nn) log_two_pos.le

theorem constant_le : 1 ≤ u.constant := by
  unfold constant
  linarith only [u.factor_nn,u.tail_nn]

end Parameters

namespace Table

variable {X Y : Type*} [Fintype Y] (T : Table X Y)
    (M : Frame X) (u : Parameters) {L : ℕ} {t : ℝ}

theorem explicit (hp : M.base.Nonempty) (hd : M.Doubling u.D)
    (hb : u.b ≤ 1) (tests : T.testRange M u L)
    (hl : u.threshold ≤ L) (ht : (L:ℝ) ≤ t) :
    T.entropyBits M ≤ u.factor * (t/L) * T.informationBits M +
      u.tail * exp (-t) * T.occupiedCost M := by
  let p := u.precision hl ht
  have h := T.metric_information M p hp hd le_rfl le_rfl (T.all_tests M u tests hb hl ht)
  have he := h.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (u.factor_bound hl ht) (T.information_nn M.base)) _)
  apply le_trans (div_le_div_of_nonneg_right he log_two_pos.le)
  change (u.factor * (t/L) * T.I M.base + 2 * u.B * exp (-t) * T.occupiedCost M)
    / log 2 ≤ _
  unfold Parameters.tail informationBits
  exact le_of_eq (by ring)

theorem finite_exp (hp : M.base.Nonempty) (hd : M.Doubling u.D)
    (hb : u.b ≤ 1) (tests : T.testRange M u L)
    (hl : u.threshold ≤ L) (ht : (L:ℝ) ≤ t) :
    T.entropyBits M ≤ u.constant * ((t/L) * T.informationBits M +
      exp (-t) * T.occupiedCost M) := by
  apply (T.explicit M u hp hd hb tests hl ht).trans
  rw [mul_add u.constant,mul_assoc u.factor,mul_assoc u.tail]
  have hn := zero_le_one.trans (u.frac hl ht)
  unfold Parameters.constant
  exact add_le_add (mul_le_mul_of_nonneg_right
    (by linarith only [u.tail_nn]) (mul_nonneg hn (T.bits_nn M)))
    (mul_le_mul_of_nonneg_right (by linarith only [u.factor_nn])
      (mul_nonneg (exp_pos _).le (T.occupied_nn M)))

/-- The finite-channel statement in bits. The one-step dyadic
covering bound D and all five data in u are fixed in advance. -/
theorem finite_bound (hp : M.base.Nonempty) (hd : M.Doubling u.D)
    (hb : u.b ≤ 1) (tests : T.testRange M u L)
    (hl : u.threshold ≤ L) (ht : (L:ℝ) ≤ t) :
    T.entropyBits M ≤ u.constant * ((t/L) * T.informationBits M +
      (2:ℝ)^(-t) * T.occupiedCost M) := by
  apply (T.finite_exp M u hp hd hb tests hl ht).trans
  refine mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right ?_ (T.occupied_nn M)) _) (zero_le_one.trans u.constant_le)
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2),exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right log_two_le_one
    ((Nat.cast_nonneg L : (0:ℝ) ≤ L).trans ht)]

end Table

end Finite

section Optimize

/-- The nonnegative part of a logarithm in bits, extended by zero
at zero. Only nonnegative arguments are used. -/
def logPlus (x : ℝ) := max 0 (log x / log 2)

theorem plus_nn (x : ℝ) : 0 ≤ logPlus x := le_max_left _ _

theorem plus_large {x : ℝ} (hx : 0 ≤ x) : x ≤ exp (logPlus x) := by
  obtain h | h := hx.eq_or_lt
  · exact h.ge.trans (exp_pos _).le
  conv_lhs => rw [← exp_log h]
  rw [exp_le_exp]
  rcases le_total (log x) 0 with h0 | h0
  · exact h0.trans (plus_nn _)
  apply le_trans _ (le_max_right _ _)
  exact (le_div_iff₀ log_two_pos).mpr (mul_le_of_le_one_right h0 log_two_le_one)

def loss (C : ℝ) := 2*C*(1+log (2*C))

theorem optimize {H I S C L : ℝ} (hh : 0 < H) (hi : 0 ≤ I) (hs : 0 ≤ S)
    (hc : 1 ≤ C) (hl : 1 ≤ L)
    (h : ∀ t ≥ L, H ≤ C * ((t/L) * I + exp (-t)*S)) :
    H * L / (L + logPlus (S/H)) ≤ loss C * I := by
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have lp : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have cl := log_nonneg (show 1 ≤ 2*C by linarith only [hc])
  let q := logPlus (S/H)
  have qn : 0 ≤ q := plus_nn _
  let t := L + log (2*C) + q
  have ht : L ≤ t := by unfold t; linarith only [cl,qn]
  have hq : S ≤ exp q * H := (div_le_iff₀ hh).mp (plus_large (div_nonneg hs hh.le))
  have h1 : 2*C * exp q ≤ exp t := by
    have ge : exp (log (2*C)+q) ≤ exp t :=
      exp_monotone (by unfold t; linarith only [lp])
    rwa [exp_add, exp_log (by positivity : 0 < 2*C)] at ge
  have tail : 2*C*(exp (-t)*S) ≤ H := by
    rw [exp_neg]
    have hh' : 2*C*S ≤ exp t * H := by
      linarith only [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*C),
        mul_le_mul_of_nonneg_right h1 hh.le]
    rw [← mul_assoc,mul_right_comm]
    exact (mul_inv_le_iff₀ (exp_pos t)).mpr (by rwa [mul_comm H])
  have h2 : H ≤ 2*C*((t/L)*I) := by linarith only [h t ht,tail]
  have h3 : H*L ≤ 2*C*t*I := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ lp] at h2
    linarith only [h2]
  have h4 : t ≤ (1+log (2*C))*(L+q) := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ L+q by linarith only [hl,qn]) cl]
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg lp qn)]
  unfold loss
  linarith only [h3, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4
    (by positivity : 0 ≤ 2*C)) hi]

end Optimize

end LocalTest
end
