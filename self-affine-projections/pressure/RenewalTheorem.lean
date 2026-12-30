import ExponentialObservation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample
variable {C : Type*} [Fintype C] {p : Law C} {c : C}
  {x r a G β σ κ η D A δ : ℝ} {d j i s k b n l : ℕ} {f : Sequence C}

open Real
variable {α : ℝ}

theorem faster {Y : Type*} [SeminormedAddCommGroup Y] {z : ℂ}
    (h : Comparison Y p c f z β κ η) (hb : β ≤ α) :
    Comparison Y p c f z α κ η := by
  intro n hn l hl A D δ hA hd hδ hδ' I F T hf hF tests hT
  have e : exp (-α*n) ≤ exp (-β*n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb) (Nat.cast_nonneg _))
  exact h n hn l hl A D δ hA hd hδ
    (hδ'.trans (mul_le_mul_of_nonneg_left e (zero_le_one.trans hA))) I F T hf hF tests hT

/-- From exponentially decaying memory of a finite iid sequence and
    cylinder tests to adjacent normalized observations. Constants are
    chosen before the exponents. The root is then chosen before any
    length, terminal weight, observation space, or operator. -/
theorem renewal (p : Law C) (c : C) (hr : 0 < r) (hr' : r < 1) (hα : 0 < α) :
    ∃ κ η ε : ℝ, 0 < κ ∧ κ ≤ 1/8 ∧ 0 < η ∧ 0 < ε ∧
      ∀ (x : ℝ), 0 ≤ x → x ≤ ε → ∀ f : Sequence C, Increments p x r f →
        ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ exp (η/2) ∧
          HasSum (Series.normalized (ordinary p (arrange f c)) z) 1 ∧
          ∀ (Y : Type*) [SeminormedAddCommGroup Y], Comparison Y p c f z α κ η := by
  let a := (1+r)/2
  have ha : r < a := by unfold a; linarith
  have h₁ : a < 1 := by unfold a; linarith
  have h₂ := hr.trans ha
  let σ := log (a/r)
  have hσ : 0 < σ := log_pos ((one_lt_div hr).mpr ha)
  have hgap : r/a ≤ exp (-σ) := by
    rw [exp_neg, show σ = log (a/r) by rfl, exp_log (div_pos h₂ hr), inv_div]
  let G := (Fintype.card C:ℝ) + 1/a
  have hG : 0 < G := by unfold G; positivity
  have hC : (Fintype.card C:ℝ) ≤ exp G := by
    apply le_trans _ (add_one_le_exp G)
    unfold G
    linarith [one_div_pos.mpr h₂]
  have hsize : 1/a ≤ exp G := by
    apply le_trans _ (add_one_le_exp G)
    unfold G
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card C)]
  let β := min α (σ/64)
  have hb : 64*β ≤ σ := by
    have : β ≤ σ/64 := min_le_right _ _
    linarith
  obtain ⟨κ,η,room⟩ := choose_room (show 0 < β by unfold β; positivity) hG hσ
  refine ⟨κ,η,radius a η σ β,room.retain,room.short,room.radius,
    radius_pos h₂ h₁ room hb,?_⟩
  intro x hx hsmall f mem
  obtain ⟨z,hn,hz,hroot,cmp⟩ :=
    exponential_observation mem c room hb hr ha h₁ hC hsize hgap hx hsmall
  exact ⟨z,hn,hz,hroot.sum,fun Y _ => faster (cmp Y) (min_le_left _ _)⟩

end Scan

end FlagRecovery.Pressure
