module
public import PrefixChoice.TradeWalk

/-!
# From the joint laws of sampled letters to the entire difference table
-/

@[expose] public noncomputable section
namespace PrefixChoice.Trade
open Finset
open scoped Classical


namespace Route

variable {U : Type}

variable [Fintype U] {T D : Board U} {s : ℤ} {m : ℕ}

def run (T : Board U) (s : ℤ) : List (Pay U m) → ℚ
  | [] => 1
  | F :: w => observe T s F (fun t => run T t w)

theorem run_correct (hs : s ∈ T.places) (hm : Fintype.card U ≤ m) (w : RouteWord U) :
    run T s (w.map (tester m)) = if can T s w then 1 else 0 := by
  induction w generalizing s with
  | nil => simp [run,hs]
  | cons p w ih =>
    rw [List.map_cons,run,observe_correct hs hm]
    by_cases h : s + jump T p ∈ T.places
    · rw [ite_eq_left h,ih h]
      simp only [can,hs,true_and]
    have h' : ¬ can T s (p::w) := fun he => h (start he.2)
    rw [ite_eq_right h,ite_eq_right h']

/-- Testing the joint observation law against an arbitrary
product of per-step functions, with initial counting measure. -/
def paySum (T : Board U) (p : List (Pay U m)) : ℚ :=
  ∑ s ∈ T.places, run T s p

theorem paySum_correct (T : Board U) (hm : Fintype.card U ≤ m) (w : RouteWord U) :
    paySum T (w.map (tester m)) = freq T T.places w := by
  unfold paySum freq
  rw [← sum_boole]
  exact sum_congr rfl fun _ h => run_correct h hm w

/-- No separation, uniqueness or connectedness assumption on either board. -/
theorem from_observations (hm : Fintype.card U ≤ m)
    (h : ∀ p : List (Pay U m), paySum T p = paySum D p) :
    ∃ e : ↥T.places ≃ ↥D.places, ∀ x y : U, ∀ i j : ↥T.places,
      T.digit x - i.val = T.digit y - j.val ↔
      D.digit x - (e i).val = D.digit y - (e j).val := by
  apply reconstruct
  intro w
  have he := h (w.map (tester m))
  rw [paySum_correct _ hm,paySum_correct _ hm] at he
  exact_mod_cast he

end Route

end PrefixChoice.Trade
