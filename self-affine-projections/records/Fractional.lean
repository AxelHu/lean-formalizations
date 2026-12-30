import Window

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Ball

/-- The index l crosses T on axis q (zero-based). Overshoot is kept. -/
structure Crossing (a : ℕ → ℕ → ℝ) (T δ c R : ℝ) (e q l n : ℕ) : Prop where
  positive : 0 ≤ c
  error : 0 ≤ R
  interior : 0 < δ ∧ δ < 1
  active : q < e
  within : l ≤ n
  ordering : Monotone (a l)
  longer : ∀ i < q, a l i ≤ T
  crosses : T ≤ a l q
  excess : a l q - T ≤ R
  first : ∀ k < l, c * ((l:ℝ) - k) - R ≤ (1-δ) * (T - a k q)
  last : ∀ k, l ≤ k → k ≤ n → c * ((k:ℝ) - l) - R ≤ δ * (a k q - T)

namespace Crossing

variable {a : ℕ → ℕ → ℝ} {T δ c R : ℝ} {e q l n : ℕ} {s : ℕ → ℝ}
  (w : Crossing a T δ c R e q l n)

include w

theorem at_crossing :
    s l - R ≤ tilted (a l) T δ e q (s l) := by
  have h := on_window (S := s l) w.active.le w.longer
    (fun i hi _ => w.crosses.trans (w.ordering hi))
  unfold tilted
  rw [h]
  have hx := mul_le_of_le_one_left (sub_nonneg.mpr w.crosses) w.interior.2.le
  linarith [w.excess]

theorem pay (ho : Osc s n c R) {k : ℕ} (hk : k ≤ n) :
    Pays s (fun i => tilted (a i) T δ e q (s i)) c R k l := by
  refine ⟨?_, ho k hk l w.within⟩
  have h := fractional_bound (a := a k) (T := T) (δ := δ) (S := s k) w.active
  refine h.trans ?_
  rcases lt_or_ge k l with h' | h'
  · have hn : (k:ℝ) ≤ l := by exact_mod_cast h'.le
    rw [abs_of_nonpos (sub_nonpos.mpr hn)]
    apply (sub_le_sub_left (le_max_left _ _) _).trans
    linarith [w.first k h']
  · have hp : (l:ℝ) ≤ k := by exact_mod_cast h'
    rw [abs_of_nonneg (sub_nonneg.mpr hp)]
    apply (sub_le_sub_left (le_max_right _ _) _).trans
    linarith [w.last k h' hk]

theorem discrete (ho : Osc s n c R) :
    let Z := total n (fun t => tilted (a t) T δ e q (s t))
    s l - R ≤ Real.log Z ∧ Real.log Z ≤ s l + 3*R + Real.log (n+1 : ℝ) := by
  have h := envelope (s := s) (f := fun t => tilted (a t) T δ e q (s t))
    (n := n) (J := {l}) (t := R) (singleton_nonempty l) w.positive w.error
    (fun _ hk => ⟨l, mem_singleton.mpr rfl, w.pay ho hk⟩)
    (fun j hj => by
      obtain rfl := mem_singleton.mp hj
      exact ⟨w.within, w.at_crossing⟩)
  simpa only [sup'_singleton] using h

end Crossing
end Ball
end FlagRecovery.Records
