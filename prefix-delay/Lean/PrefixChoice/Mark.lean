module
public import PrefixChoice.Precision
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Testing one pair of observations on all integer columns at once
-/

@[expose] public section
namespace PrefixChoice.Delay

open Finset
open scoped Classical
variable {A : Type*} [Fintype A] {p : ℕ} [Fact p.Prime]

noncomputable def weight (p : ℕ) (t : ℚ) (a : ℤ) :=
  if (p : ℤ) ∣ a then t else 1

noncomputable def coeff (legal : A → Prop) (f : A → ZMod p) (a : A) : ℤ :=
  if legal a then 1 else (f a).val

noncomputable def form (legal : A → Prop) (w : A → ℤ) (f : A → ZMod p) : ℤ :=
  ∑ a, coeff legal f a * w a

def defect (p : ℕ) (legal : A → Prop) (w : A → ℤ) : Prop :=
  ∃ a, ¬ legal a ∧ (w a : ZMod p) ≠ 0

noncomputable def spike (a : A) (x : ZMod p) (b : A) :=
  if b = a then x else 0

variable {legal : A → Prop} {w : A → ℤ} {t : ℚ}

theorem form_step {a : A} (hn : ¬ legal a) (f : A → ZMod p) (x : ZMod p) :
    (form legal w (f + spike a x) : ZMod p) =
    (form legal w f : ZMod p) + x * (w a : ZMod p) := by
  have h (b : A) :
      (coeff legal (f + spike a x) b : ZMod p) =
      (coeff legal f b : ZMod p) + spike a x b := by
    by_cases he : b = a
    · subst b
      simp [coeff,hn,spike]
    by_cases hb : legal b <;> simp [coeff,hb,spike,he]
  simp only [form,Int.cast_sum,Int.cast_mul,h,add_mul,sum_add_distrib]
  simp [spike,ite_mul]

theorem form_avg [DecidableEq A] (hd : defect p legal w) (t : ℚ) :
    (p : ℚ) * ∑ f : A → ZMod p, weight p t (form legal w f) =
      (Fintype.card (A → ZMod p) : ℚ) * (p + t - 1) := by
  obtain ⟨a,hn,ha⟩ := hd
  calc
    _ = ∑ x : ZMod p, ∑ f : A → ZMod p,
        weight p t (form legal w (f + spike a x)) := by
      have h (x : ZMod p) : ∑ f, weight p t (form legal w (f + spike a x)) =
          ∑ f : A → ZMod p, weight p t (form legal w f) :=
        Equiv.sum_comp (Equiv.addRight (spike a x)) fun f => weight p t (form legal w f)
      simp [h,ZMod.card]
    _ = _ := by
      rw [sum_comm]
      have h (f : A → ZMod p) (x : ZMod p) :
          weight p t (form legal w (f + spike a x)) =
          1 + if x = -(form legal w f : ZMod p) / (w a : ZMod p) then t - 1 else 0 := by
        have e : (p : ℤ) ∣ form legal w (f + spike a x) ↔
            x = -(form legal w f : ZMod p) / (w a : ZMod p) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,form_step hn,eq_div_iff ha,
            add_comm,eq_neg_iff_add_eq_zero]
        simp only [weight,e]
        split <;> ring
      simp only [h,sum_add_distrib,Fintype.sum_ite_eq',sum_const,card_univ,
        ZMod.card,nsmul_eq_mul,mul_one]
      ring

theorem weight_range (ht : 0 ≤ t) (hu : t ≤ 1) (p : ℕ) (a : ℤ) :
    0 ≤ weight p t a ∧ weight p t a ≤ 1 := by
  unfold weight
  split <;> simp [ht,hu]

end PrefixChoice.Delay
