module
public import PrefixChoice.Windows

/-!
# Integer translations and tests at a common starting point
-/

@[expose] public noncomputable section
namespace PrefixChoice.Trade
open Finset
open scoped Classical


namespace Route

variable {U : Type}

abbrev Step (U : Type) := U × U
abbrev RouteWord (U : Type) := List (Step U)

structure Board (U : Type) where
  digit : U → ℤ
  places : Finset ℤ

def jump (T : Board U) (p : Step U) := T.digit p.2 - T.digit p.1

def finish (T : Board U) (s : ℤ) : RouteWord U → ℤ
  | [] => s
  | p :: w => finish T (s + jump T p) w

def can (T : Board U) (s : ℤ) : RouteWord U → Prop
  | [] => s ∈ T.places
  | p :: w => s ∈ T.places ∧ can T (s + jump T p) w

def back : RouteWord U → RouteWord U
  | [] => []
  | p :: w => back w ++ [p.swap]

variable {T : Board U} {s t : ℤ} {a b w : RouteWord U}

@[simp] theorem empty (T : Board U) (s : ℤ) : can T s [] ↔ s ∈ T.places := by rfl

theorem start (h : can T s w) : s ∈ T.places := by
  cases w
  · exact h
  exact h.1

theorem arrive (h : can T s w) : finish T s w ∈ T.places := by
  induction w generalizing s with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

theorem finish_shift (T : Board U) (s t : ℤ) (w : RouteWord U) :
    finish T (s+t) w = finish T s w + t := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih =>
    rw [finish,show s+t+jump T p = s+jump T p+t by omega,ih,finish]

@[simp] theorem finish_append (T : Board U) (s : ℤ) (a b : RouteWord U) :
    finish T s (a++b) = finish T (finish T s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem can_append : can T s (a++b) ↔ can T s a ∧ can T (finish T s a) b := by
  induction a generalizing s with
  | nil =>
    simp only [List.nil_append,finish,empty]
    exact ⟨fun h => ⟨start h,h⟩,And.right⟩
  | cons p w ih => rw [List.cons_append,can,ih,can,finish,and_assoc]

theorem back_jump (T : Board U) (s : ℤ) (p : Step U) :
    s + jump T p + jump T p.swap = s := by
  simp only [jump,Prod.fst_swap,Prod.snd_swap]
  omega

theorem reverse_finish (T : Board U) (s : ℤ) (a : RouteWord U) :
    finish T (finish T s a) (back a) = s := by
  induction a generalizing s with
  | nil => rfl
  | cons p a ih =>
    rw [finish,back,finish_append,ih,finish,finish,back_jump]

theorem reverse_can (h : can T s a) : can T (finish T s a) (back a) := by
  induction a generalizing s with
  | nil => exact h
  | cons p a ih =>
    rw [can] at h
    rw [back,finish,can_append,reverse_finish]
    refine ⟨ih h.2,start h.2,?_⟩
    change s + jump T p + jump T p.swap ∈ T.places
    rw [back_jump]
    exact h.1

def both (a b : RouteWord U) := a ++ (back a ++ b)

theorem both_iff : can T s (both a b) ↔ can T s a ∧ can T s b := by
  rw [both,can_append,can_append,reverse_finish]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,reverse_can h.1,h.2⟩⟩

end Route

end PrefixChoice.Trade
