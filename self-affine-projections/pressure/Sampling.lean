import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Sample


variable {Ω C : Type*} [Fintype Ω] {Y : Type*}

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

def Reads (letter : Ω → ℕ → C) (s : Finset ℕ) (f : Ω → Y) :=
  ∀ x y, (∀ i ∈ s, letter x i = letter y i) → f x = f y

def avg (P : Law Ω) (f : Ω → ℝ) := ∑ x, P.p x * f x

def l1 [SeminormedAddCommGroup Y] (P : Law Ω) (f : Ω → Y) :=
  avg P fun x => ‖f x‖

def Independent (P : Law Ω) (letter : Ω → ℕ → C) :=
  ∀ (s t : Finset ℕ) (f g : Ω → ℝ), Disjoint s t →
    Reads letter s f → Reads letter t g →
    avg P (fun x => f x * g x) = avg P f * avg P g

variable (P : Law Ω) {letter : Ω → ℕ → C}

theorem avg_le {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : avg P f ≤ avg P g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.pos x)

theorem avg_const (a : ℝ) : avg P (fun _ => a) = a := by
  rw [avg, ← sum_mul, P.total, one_mul]

theorem avg_nonneg {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg P f :=
  sum_nonneg fun x _ => mul_nonneg (P.pos x) (h x)

theorem avg_mul (a : ℝ) (f : Ω → ℝ) :
    avg P (fun x => a * f x) = a * avg P f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem avg_add (f g : Ω → ℝ) :
    avg P (fun x => f x + g x) = avg P f + avg P g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    avg P (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg P (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem independent_prod (hp : Independent P letter)
    (s : Finset ℕ) (windows : ℕ → Finset ℕ) (f : ℕ → Ω → ℝ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (windows i) (windows j))
    (hr : ∀ i ∈ s, Reads letter (windows i) (f i)) :
    avg P (fun x => ∏ i ∈ s, f i x) = ∏ i ∈ s, avg P (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, avg_const]
  | @insert a s ha ih =>
    have hs : s ⊆ insert a s := subset_insert _ _
    have hne : ∀ b ∈ s, a ≠ b := by
      intro b hb e
      subst b
      contradiction
    have dis : Disjoint (windows a) (s.biUnion windows) := by
      apply disjoint_left.mpr
      intro i hi hj
      obtain ⟨b, hb, hi'⟩ := mem_biUnion.mp hj
      exact disjoint_left.mp
        (hd a (mem_insert_self _ _) b (hs hb) (hne b hb)) hi hi'
    have dep : Reads letter (s.biUnion windows) (fun x => ∏ i ∈ s, f i x) := by
      intro x y hxy
      exact prod_congr rfl fun i hi => hr i (hs hi) x y
        fun j hj => hxy j (mem_biUnion.mpr ⟨i,hi,hj⟩)
    simp only [prod_insert ha]
    rw [hp _ _ _ _ dis (hr _ (mem_insert_self _ _)) dep,
        ih (fun i hi j hj => hd i (hs hi) j (hs hj)) (fun i hi => hr i (hs hi))]

section Norms
variable [SeminormedAddCommGroup Y]

theorem l1_nonneg (f : Ω → Y) : 0 ≤ l1 P f :=
  avg_nonneg P fun _ => norm_nonneg _

theorem l1_le {f : Ω → Y} {a : ℝ} (h : ∀ x, ‖f x‖ ≤ a) : l1 P f ≤ a :=
  (avg_le P (g := fun _ => a) h).trans_eq (avg_const P a)

theorem l1_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → Y) :
    l1 P (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, l1 P (f i) := by
  unfold l1
  rw [← avg_sum P s (fun i x => ‖f i x‖)]
  exact avg_le P fun x => norm_sum_le _ _

theorem l1_add (f g : Ω → Y) :
    l1 P (fun x => f x + g x) ≤ l1 P f + l1 P g := by
  unfold l1
  rw [← avg_add]
  exact avg_le P fun x => norm_add_le _ _

end Norms

end Sample

end FlagRecovery.Pressure
