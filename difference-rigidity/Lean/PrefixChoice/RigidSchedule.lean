module
public import PrefixChoice.RigidReport

/-!
# The conditional law of a full schedule removes the unknown denominators
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

open PrefixChoice.Trade.Route

namespace Trial

variable {A S : Type} {m n : ℕ}

abbrev Schedule (A S : Type) (m n : ℕ) := Fin n → Test A S m

abbrev Tape (A : Type) (m n : ℕ) := Fin n → Report A m

def prob : {n : ℕ} → Schedule A S m n → S → Tape A m n → ℚ
  | 0, _, _, _ => 1
  | _ + 1, d, s, r =>
      (d 0).likelihood s (r 0) *
        prob (fun j => d j.succ) ((d 0).move s (r 0)) (fun j => r j.succ)

def works : {n : ℕ} → Schedule A S m n → S → Prop
  | 0, _, _ => True
  | _ + 1, d, s => (d 0).succeeds s ∧
      works (fun j => d j.succ) ((d 0).next s (d 0).ask (d 0).want)

def success (d : Schedule A S m n) (s : S) : ℚ := if works d s then 1 else 0

def reward (d : Schedule A S m n) (r : Tape A m n) : ℚ :=
  ∏ j, (d j).signal (r j)

theorem success_step (d : Schedule A S m (n+1)) (s : S) :
    success d s = if (d 0).succeeds s then
      success (fun j : Fin n => d j.succ) ((d 0).next s (d 0).ask (d 0).want) else 0 := by
  by_cases h : (d 0).succeeds s <;> simp [success,works,h]

theorem idle_step (d : Schedule A S m (n+1)) (s : S)
    (h : (d 0).want = (d 0).ask) :
    success d s = success (fun j : Fin n => d j.succ) s := by
  have he : (d 0).succeeds s := by
    unfold Test.succeeds
    rw [h]
    exact (d 0).stay s _ (d 0).valid
  rw [success_step,ite_eq_left he,h,(d 0).loop]

theorem split_tape [Fintype A] (f : Tape A m (n+1) → ℚ) :
    ∑ r, f r = ∑ a, ∑ r : Tape A m n, f (Fin.cons a r) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Report A m)),
    Fintype.sum_prod_type]
  rfl

theorem read_tape [Fintype A] (d : Schedule A S m n) (s : S) :
    ∑ r, prob d s r * reward d r = success d s := by
  induction n generalizing s with
  | zero =>
    simp [prob,reward,success,works]
  | succ n ih =>
    rw [split_tape,success_step,← Test.posterior (D := d 0) s
      (fun t => success (fun j : Fin n => d j.succ) t)]
    apply sum_congr rfl
    intro a _
    rw [← ih (fun j : Fin n => d j.succ) ((d 0).move s a),mul_sum]
    apply sum_congr rfl
    intro r _
    rw [prob]
    unfold reward
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    ring

end Trial

end PrefixChoice.Rigid
