import Sampling
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Sample


open Classical
variable {Ω C R : Type*} [NormedField R] {letter : Ω → ℕ → C} {s : Finset ℕ}

abbrev Pattern (s : Finset ℕ) (C : Type*) := (i : ↥s) → C

def word (letter : Ω → ℕ → C) (s : Finset ℕ) (x : Ω) : Pattern s C :=
  fun i => letter x i.val

/-- Unrealized patterns carry no coefficient. -/
def coeff (letter : Ω → ℕ → C) (s : Finset ℕ) (f : Ω → R) (v : Pattern s C) :=
  if h : ∃ x, word letter s x = v then f h.choose else 0

def mask (letter : Ω → ℕ → C) (v : Pattern s C) (c : R) (x : Ω) :=
  c * ∏ i : ↥s, if letter x i.val = v i then 1 else 0

theorem mask_eq (v : Pattern s C) (c : R) (x : Ω) :
    mask letter v c x = if v = word letter s x then c else 0 := by
  have he : (∀ i : ↥s, i ∈ univ → letter x i.val = v i) ↔ v = word letter s x := by
    constructor
    · exact fun h => funext fun i => (h i (mem_univ _)).symm
    intro h i _
    exact (congrFun h i).symm
  rw [mask, prod_ite_zero, prod_const_one, mul_ite, mul_one, mul_zero]
  split <;> split <;> tauto

theorem coeff_word {f : Ω → R} (hr : Reads letter s f) (x : Ω) :
    coeff letter s f (word letter s x) = f x := by
  have h : ∃ y, word letter s y = word letter s x := ⟨x,rfl⟩
  rw [coeff, dif_pos h]
  exact hr _ _ fun i hi => congrFun h.choose_spec ⟨i,hi⟩

theorem coeff_norm {f : Ω → R} {B : ℝ} (hb : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B)
    (v : Pattern s C) : ‖coeff letter s f v‖ ≤ B := by
  unfold coeff
  split
  · exact hf _
  rwa [norm_zero]

variable [Fintype C]

theorem string_expansion {f : Ω → R} (hr : Reads letter s f) :
    f = ∑ v : Pattern s C, mask letter v (coeff letter s f v) := by
  ext x
  rw [sum_apply]
  simp only [mask_eq, Fintype.sum_ite_eq', coeff_word hr]

theorem string_price {f : Ω → R} {B : ℝ} (hb : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) :
    ∑ v : Pattern s C, ‖coeff letter s f v‖ ≤ (Fintype.card C : ℝ) ^ s.card * B := by
  refine (sum_le_sum (fun v _ => coeff_norm (letter := letter) hb hf v)).trans_eq ?_
  simp [Pattern, sum_const, nsmul_eq_mul]

variable {Y : Type*} [SeminormedAddCommGroup Y]

/-- Only cylinder tests on the specified number of sites are required. -/
def Tests (T : (Ω → R) →+ Y) (letter : Ω → ℕ → C) (m : ℕ) (e : ℝ) :=
  ∀ (s : Finset ℕ), s.card ≤ m → ∀ (v : Pattern s C) (c : R),
    ‖T (mask letter v c)‖ ≤ e * ‖c‖

theorem string_test [Nonempty C] {T : (Ω → R) →+ Y} {m : ℕ} {e B : ℝ}
    (he : 0 ≤ e) (test : Tests T letter m e) (h : s.card ≤ m)
    {f : Ω → R} (hr : Reads letter s f) (hb : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖T f‖ ≤ e * ((Fintype.card C : ℝ) ^ m * B) := by
  rw [string_expansion hr, map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun v _ => test s h v _).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((string_price hb hf).trans ?_) he
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr (Fintype.card_pos (α := C))) h) hb

end Sample

end FlagRecovery.Pressure
