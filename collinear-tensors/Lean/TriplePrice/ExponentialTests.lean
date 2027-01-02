module
public import TriplePrice.FiniteHinges
public import TriplePrice.SmithEnergy
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# At most one threshold per nonzero target factor

The target fixes a finite test set for each exponential objective, before the
competing matrix and its dimension are known. There is no equal-rank proviso.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]
variable {f β : ℝ}

theorem compare_mix (x : I → ℝ) (y : J → ℝ) (L : List (ℝ × ℝ))
    (hp : ∀ a ∈ L, 0 < a.1)
    (hc : ∀ a ∈ L, f * energy y a.2 ≤ energy x a.2) :
    f * ∑ j, mix L (y j) ≤ ∑ i, mix L (x i) := by
  induction L with
  | nil => simp [mix]
  | cons a L ih =>
    rcases a with ⟨p, c⟩
    have h₁ := mul_le_mul_of_nonneg_left (hc (p, c) List.mem_cons_self)
      (hp (p, c) List.mem_cons_self).le
    have h₂ := ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
      (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    simp only [mix, sum_add_distrib, ← mul_sum, mul_add]
    rw [mul_left_comm f p]
    exact add_le_add h₁ h₂

def phi (x : I → ℝ) (β : ℝ) := ∑ i, Real.exp (-β * x i)

theorem exponential_support (hβ : 0 < β) (x : ℝ) :
    Supports (fun t => Real.exp (-β * t)) x := by
  intro _
  refine ⟨β * Real.exp (-β * x), mul_pos hβ (Real.exp_pos _), fun t => ?_⟩
  calc
    _ = Real.exp (-β * x) * (β * (x - t) + 1) := by ring
    _ ≤ Real.exp (-β * x) * Real.exp (β * (x - t)) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

universe v
theorem finite_tests (y : J → ℝ) (hβ : 0 < β) :
    ∃ T : List ℝ, T.length ≤ Fintype.card J ∧
      ∀ {K : Type v} [Fintype K] (x : K → ℝ) (f : ℝ),
        (∀ c ∈ T, f * energy y c ≤ energy x c) → f * phi y β ≤ phi x β := by
  let g := fun t => Real.exp (-β * t)
  obtain ⟨L, hl, hp, hu, he⟩ := supporting_mix y univ g
    (fun t => (Real.exp_pos _).le) (fun _ => exponential_support hβ _) (by simp)
  refine ⟨L.map Prod.snd, by simpa using hl, ?_⟩
  intro K _ x f h
  have hc := compare_mix x y L hp (f := f) (fun a ha => h _ (List.mem_map_of_mem ha))
  rw [show (∑ j, mix L (y j)) = phi y β from sum_congr rfl fun j _ => he j] at hc
  exact hc.trans (sum_le_sum fun i _ => hu (x i))

theorem compare_phi (x : I → ℝ) (y : J → ℝ) (hβ : 0 < β)
    (hc : ∀ c, f * energy y c ≤ energy x c) :
    f * phi y β ≤ phi x β := by
  obtain ⟨_, _, h⟩ := finite_tests y hβ
  exact h x f (fun c _ => hc c)

end TriplePrice.Descent
