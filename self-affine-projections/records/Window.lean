import Envelope

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Ball

/-- Horizontal rank q+1, indexed from zero. Costs below are logarithms.
The window begins at zero or at the crossing of the next axis. -/
structure Window (a : ℕ → ℕ → ℝ) (T c R : ℝ) (e q l u n : ℕ) : Prop where
  positive : 0 ≤ c
  error : 0 ≤ R
  ordered : ∀ k, Monotone (a k)
  rank_le : q + 1 ≤ e
  begins : l ≤ u
  ends : u ≤ n
  long : ∀ k ≤ u, a k q ≤ T
  short : q + 1 < e → ∀ k, l ≤ k → T ≤ a k (q+1)
  early : ∀ k < l, q + 1 < e ∧ c * ((l:ℝ) - k) - R ≤ T - a k (q+1)
  late : ∀ k, u < k → k ≤ n → c * ((k:ℝ) - u) - R ≤ a k q - T

def Osc (s : ℕ → ℝ) (n : ℕ) (c R : ℝ) :=
  ∀ k ≤ n, ∀ j ≤ n, s k ≤ s j + √(4 * c * |(k:ℝ) - j| * R) + R

namespace Window

variable {a : ℕ → ℕ → ℝ} {T c R : ℝ} {e q l u n : ℕ} {s : ℕ → ℝ}
  (w : Window a T c R e q l u n)

include w

theorem exact_cost {k : ℕ} (hk : k ∈ Icc l u) :
    cost (a k) T e (q+1) (s k) = s k := by
  apply on_window w.rank_le
  · intro i hi
    exact (w.ordered k (Nat.le_of_lt_succ hi)).trans (w.long k (mem_Icc.mp hk).2)
  · intro i hi he
    exact (w.short (lt_of_le_of_lt hi he) k (mem_Icc.mp hk).1).trans (w.ordered k hi)

theorem pay (ho : Osc s n c R) {k : ℕ} (hk : k ≤ n) :
    ∃ j ∈ Icc l u, Pays s (fun t => cost (a t) T e (q+1) (s t)) c R k j := by
  by_cases h : k < l
  · obtain ⟨he, hpen⟩ := w.early k h
    have hn : (k:ℝ) ≤ l := by exact_mod_cast h.le
    refine ⟨l, mem_Icc.mpr ⟨le_rfl, w.begins⟩, ?_, ho k hk l (w.begins.trans w.ends)⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hn)]
    linarith [left (a := a k) (S := s k) (T := T) he]
  by_cases h' : u < k
  · have hp : (u:ℝ) ≤ k := by exact_mod_cast h'.le
    refine ⟨u, mem_Icc.mpr ⟨w.begins, le_rfl⟩, ?_, ho k hk u w.ends⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hp)]
    linarith [right (a := a k) (S := s k) (T := T) w.rank_le, w.late k h' hk]
  · have hmem : k ∈ Icc l u := mem_Icc.mpr ⟨le_of_not_gt h, le_of_not_gt h'⟩
    refine ⟨k, hmem, ?_, ho k hk k hk⟩
    simpa only [sub_self, abs_zero, mul_zero, sub_zero, w.exact_cost (s := s) hmem]
      using (le_add_of_nonneg_right w.error : s k ≤ s k + R)

theorem discrete (ho : Osc s n c R) :
    let peak := (Icc l u).sup' (nonempty_Icc.mpr w.begins) s
    let Z := total n (fun t => cost (a t) T e (q+1) (s t))
    peak ≤ Real.log Z ∧ Real.log Z ≤ peak + 3*R + Real.log (n+1 : ℝ) := by
  have h := envelope (s := s) (f := fun t => cost (a t) T e (q+1) (s t))
    (n := n) (J := Icc l u) (t := 0) (nonempty_Icc.mpr w.begins) w.positive w.error
    (fun _ hk => w.pay ho hk)
    (fun j hj => ⟨(mem_Icc.mp hj).2.trans w.ends, by simp only [w.exact_cost (s := s) hj, sub_zero, le_refl]⟩)
  simpa only [sub_zero] using h

end Window
end Ball
end FlagRecovery.Records
