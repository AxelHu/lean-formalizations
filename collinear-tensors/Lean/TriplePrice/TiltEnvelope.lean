module
public import TriplePrice.BlockEnvelope
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


theorem Above.tilt {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ b, f b ≤ x + C * d b) : Above d f x := by
  intro ε hε
  have hpos : 0 < C + 1 := by linarith
  refine ⟨ε / (C+1), div_pos hε hpos, ?_⟩
  intro b hb
  have h := mul_le_mul_of_nonneg_left hb.le hC
  have he := div_mul_cancel₀ ε hpos.ne'
  linarith only [ht b, h, he, div_pos hε hpos]

/-- Every individual tilt gives a local linear error. Taking its infimum
works even at a face, with no optimal finite tilt or uniform slope bound. -/
theorem Above.tilt_inf {Θ : Type*} [Nonempty Θ] (a : Θ → ℝ) (hd : Approaches d)
    (hf : Bounded f) (h : ∀ θ, ∃ C : ℝ, 0 ≤ C ∧ ∀ b, f b ≤ a θ + C * d b) :
    BddBelow (Set.range a) ∧ Above d f (sInf (Set.range a)) := by
  have hl : profile d f ∈ lowerBounds (Set.range a) := by
    rintro _ ⟨θ, rfl⟩
    obtain ⟨_, hc, ht⟩ := h θ
    exact (Above.tilt hc ht).profile_le hd hf
  have he := le_csInf (Set.range_nonempty a) hl
  refine ⟨⟨_,hl⟩, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := profile_upper hf d ε hε
  exact ⟨δ,hδ,fun b hb => (hu b hb).trans (add_le_add he le_rfl)⟩

/-- In a fixed system of degree coordinates the l¹ distance suffices.
The constants need only bound the given linear tilt. -/
def error [Fintype V] (z μ : V → ℝ) := ∑ j, |z j - μ j|

theorem error_nonneg [Fintype V] (z μ : V → ℝ) : 0 ≤ error z μ :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem error_zero [Fintype V] (z μ : V → ℝ) : error z μ = 0 ↔ z = μ := by
  constructor
  · intro h
    exact funext fun j => sub_eq_zero.mp (abs_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (z i - μ i))).mp h j (mem_univ j)))
  intro h
  simp [h, error]

def pairing [Fintype V] (θ z : V → ℝ) := ∑ j, θ j * z j

theorem tilt_control [Fintype V] (θ : V → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z μ, pairing θ μ - pairing θ z ≤ C * error z μ := by
  let C := ∑ j, |θ j|
  refine ⟨C, sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro z μ
  rw [pairing, pairing, ← sum_sub_distrib, error, mul_sum]
  apply sum_le_sum
  intro i hi
  have h : |θ i| ≤ C := single_le_sum (f := fun j => |θ j|) (fun _ _ => abs_nonneg _) hi
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem coordinate_tilts [Fintype V] (z : B → V → ℝ) (μ : V → ℝ)
    (A : (V → ℝ) → ℝ) (hd : Approaches (fun b => error (z b) μ)) (hf : Bounded f)
    (ht : ∀ θ b, f b + pairing θ (z b) ≤ A θ) :
    Above (fun b => error (z b) μ) f (sInf (Set.range (fun θ => A θ - pairing θ μ))) := by
  refine (Above.tilt_inf _ hd hf ?_).2
  intro θ
  obtain ⟨C, hc, he⟩ := tilt_control θ
  exact ⟨C,hc,fun b => by linarith only [he (z b) μ, ht θ b]⟩

end TriplePrice.Mean
