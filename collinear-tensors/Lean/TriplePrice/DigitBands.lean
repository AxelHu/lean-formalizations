module
public import TriplePrice.CopiedGap
public import TriplePrice.CrossedRatios

@[expose] public section
noncomputable section
namespace TriplePrice.Charged.Bands
open Finset

variable {p e f i j : ℕ} {β x y t a b c d : ℝ}

/-- Indices start at zero at the most significant end. -/
def cap (p e i : ℕ) := if i < e then A p / (p:ℝ)^i else 0
def base (p e i : ℕ) := ((e-(i+1) : ℕ):ℝ) / (p:ℝ)^(i+1)
def fill (p e i : ℕ) (x : ℝ) :=
  min (cap p e i) x - min (cap p e (i+1)) x
def start (p e i : ℕ) := base p e i + cap p e (i+1)
def weight (p e i : ℕ) (x : ℝ) := start p e i + fill p e i x

theorem cap_zero (p : ℕ) (he : 0 < e) : cap p e 0 = A p := by
  simp [cap,he]

theorem cap_nonneg (hp : 2 ≤ p) (e i : ℕ) : 0 ≤ cap p e i := by
  unfold cap
  split
  · exact div_nonneg (levels_pos hp).1.le (pow_pos (p_pos hp) _).le
  exact le_rfl

theorem base_nonneg (hp : 2 ≤ p) (e i : ℕ) : 0 ≤ base p e i :=
  div_nonneg (Nat.cast_nonneg _) (pow_pos (p_pos hp) _).le

theorem cap_anti (hp : 2 ≤ p) (e : ℕ) : Antitone (cap p e) := by
  intro i j hij
  by_cases h : j < e
  · simp only [cap,ite_eq_left h,ite_eq_left (hij.trans_lt h)]
    exact div_le_div_of_nonneg_left (levels_pos hp).1.le (pow_pos (p_pos hp) _)
      (pow_le_pow_right₀ (by linarith [p_real hp]) hij)
  exact (show cap p e j = 0 by simp [cap,h]).le.trans (cap_nonneg hp e i)

theorem base_anti (hp : 2 ≤ p) (e : ℕ) : Antitone (base p e) := by
  intro i j hij
  exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast (show e-(j+1) ≤ e-(i+1) by omega))
    (pow_pos (p_pos hp) _) (pow_le_pow_right₀ (by linarith [p_real hp]) (by omega))

theorem fill_nonneg (hp : 2 ≤ p) (e i : ℕ) (x : ℝ) : 0 ≤ fill p e i x :=
  sub_nonneg.mpr (min_le_min_right _ (cap_anti hp e (Nat.le_succ i)))

theorem fill_le (hp : 2 ≤ p) (e i : ℕ) (x : ℝ) :
    fill p e i x ≤ cap p e i - cap p e (i+1) := by
  have hl := cap_anti hp e (Nat.le_succ i)
  unfold fill
  rcases le_total (cap p e (i+1)) x with h|h
  · rw [min_eq_left h]
    exact sub_le_sub (min_le_left ..) le_rfl
  rw [min_eq_right h,min_eq_right (h.trans hl),sub_self]
  exact sub_nonneg.mpr hl

theorem fill_bot (hp : 2 ≤ p) (h : x ≤ cap p e (i+1)) :
    fill p e i x = 0 := by
  unfold fill
  rw [min_eq_right h,min_eq_right (h.trans (cap_anti hp e (Nat.le_succ i))),sub_self]

theorem fill_top (hp : 2 ≤ p) (h : cap p e i ≤ x) :
    fill p e i x = cap p e i - cap p e (i+1) := by
  unfold fill
  rw [min_eq_left h,min_eq_left ((cap_anti hp e (Nat.le_succ i)).trans h)]

theorem fill_mono (hp : 2 ≤ p) (e i : ℕ) : Monotone (fill p e i) := by
  intro x y h
  rcases le_total x (cap p e (i+1)) with hl|hl
  · rw [fill_bot hp hl]
    exact fill_nonneg hp e i y
  unfold fill
  rw [min_eq_left hl,min_eq_left (hl.trans h)]
  exact sub_le_sub (min_le_min_left _ h) le_rfl

theorem sum_fill (p : ℕ) (he : 0 < e) (hx : 0 ≤ x) :
    ∑ i ∈ range e, fill p e i x = min (A p) x := by
  unfold fill
  rw [sum_range_sub' (fun i => min (cap p e i) x)]
  simp [cap_zero p he,show cap p e e=0 by simp [cap],hx]

theorem weight_middle (hl : cap p e (i+1) ≤ x) (hu : x ≤ cap p e i) :
    weight p e i x = base p e i + x := by
  unfold weight start fill
  rw [min_eq_right hu,min_eq_left hl]
  ring

end TriplePrice.Charged.Bands
