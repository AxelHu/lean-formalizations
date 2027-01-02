module
public import PrefixChoice.Mark

/-!
# Keeping one of two pairs and randomly contracting the other
-/

@[expose] public section
namespace PrefixChoice.Delay
open Finset
open scoped Classical

abbrev Trial (A : Type*) (p : ℕ) := Bool × (A → ZMod p)

variable {A : Type*} [Fintype A] {p : ℕ} [Fact p.Prime]

noncomputable def rate (p : ℕ) (t : ℚ) :=
  (2 * p + t - 1) / (2 * p)

noncomputable def paid (l : Bool → A → Prop) (w : Bool → A → ℤ) (s : Trial A p) :=
  form (l s.1) (w s.1) s.2

def spoiled (p : ℕ) (l : Bool → A → Prop) (w : Bool → A → ℤ) : Prop :=
  ∃ b, defect p (l b) (w b)

variable {l : Bool → A → Prop} {w : Bool → A → ℤ} {t : ℚ}

theorem prime_ge_one (p : ℕ) [Fact p.Prime] : 1 ≤ (p : ℚ) := by
  exact_mod_cast (Fact.out : p.Prime).one_le

theorem rate_range (ht : 0 ≤ t) (hu : t ≤ 1) (p : ℕ) [Fact p.Prime] :
    0 ≤ rate p t ∧ rate p t ≤ 1 := by
  have hp := prime_ge_one p
  unfold rate
  exact ⟨div_nonneg (by linarith) (by linarith),
    (div_le_iff₀ (by linarith : (0 : ℚ) < 2*p)).mpr (by linarith)⟩

private theorem average_arithmetic {a b t z p : ℚ} (h : p * a = z * (p + t - 1))
    (k : p * b ≤ p*z) :
    (a+b)*(2*p) ≤ 2*z*(2*p+t-1) := by
  linarith

theorem trial_avg [DecidableEq A] (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∑ s : Trial A p, weight p t (paid l w s)) ≤
      (Fintype.card (Trial A p) : ℚ) * (if spoiled p l w then rate p t else 1) := by
  by_cases h : spoiled p l w
  · rw [ite_eq_left h, Fintype.sum_prod_type, Fintype.sum_bool]
    obtain ⟨b,hb⟩ := h
    have hp := prime_ge_one p
    let Z := (Fintype.card (A → ZMod p) : ℚ)
    have ha := form_avg hb t
    have hl (a : Bool) :
        ∑ f : A → ZMod p, weight p t (form (l a) (w a) f) ≤ Z := by
      simpa [Z] using sum_le_sum (s := (univ : Finset (A → ZMod p)))
        (fun f _ => (weight_range ht hu p (form (l a) (w a) f)).2)
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
      rate,← mul_div_assoc, le_div_iff₀ (by linarith : (0 : ℚ) < 2 * p)]
    have hw := mul_le_mul_of_nonneg_left (hl (!b)) (by linarith : (0 : ℚ) ≤ p)
    unfold Z at hw
    cases b
    · rw [add_comm (∑ y : A → ZMod p, weight p t (paid l w (true,y)))]
      exact average_arithmetic ha hw
    · exact average_arithmetic ha hw
  · rw [ite_eq_right h,mul_one]
    simpa using sum_le_sum (s := (univ : Finset (Trial A p)))
      (fun s _ => (weight_range ht hu p (paid l w s)).2)

end PrefixChoice.Delay
