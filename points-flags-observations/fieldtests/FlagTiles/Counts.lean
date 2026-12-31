import FlagTiles.Transport
import FlagTiles.Lists

/-! # Coarse mesh and endpoint lists -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Changes

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}

lemma diameter_nn (d : ℕ) : 0 ≤ diameter d :=
  mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (size_ge _))

theorem changes (hx : CutRecovery.Lower X) (hy : CutRecovery.Lower Y)
    (he : mesh s X = mesh s Y) (hg : Gap s t H) (hh : 0 ≤ H) :
    Near ((scale t X)⁻¹ * scale t Y) (H*diameter d) := by
  have hl := scale_lower s hx
  have hr := scale_lower s hy
  have h := squeeze hg (lower_mul (lower_inv hl) hr) (same hl hr he) hh (diameter_nn d)
  rw [scale_relative,turn_scale] at h
  rw [scale_relative]
  exact h

variable {Ω Y₀ : Type*} {F : Ω → Frame d} {B : Set Ω} {v : Ω → Y₀}

/-- A fixed fine reading controls a second reading uniformly over all
histories. The two families of widths need not be nested. -/
theorem conditional_mesh (v : Ω → Y₀) (hx : ∀ x ∈ B, CutRecovery.Lower (F x))
    (hg : Gap s t H) (hh : 0 ≤ H) :
    MeshCounts.On B v (fun x ↦ mesh s (F x)) (fun x ↦ mesh t (F x))
      (price d (1+H*diameter d)) :=
  conditional (add_nonneg zero_le_one (mul_nonneg hh (diameter_nn d)))
    (fun x h ↦ scale_lower t (hx x h))
    (fun x h y k _ e ↦ (changes (hx x h) (hx y k) e hg hh).bound)

end Changes

section Endpoint

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}
variable {Ω E : Type*} {F G : Ω → Frame d} {B : Set Ω} {v : Ω → E}
    {P : E → Frame d} {a : E → Block d}

lemma output_lower (hx : Join X K U s) : CutRecovery.Lower X := by
  rw [written hx]
  exact lower_mul hx.word (turn_lower s hx.tail)

theorem at_end (hx : Join X K U s) (hy : Join Y K V s)
    (h : Gap s t H) (hh : 0 ≤ H)
    (hu : Bound U⁻¹ C) (hv : Bound V C) (hc : 0 ≤ C) :
    Bound ((scale t X)⁻¹ * scale t Y) (1+H*(d*(C*C))) := by
  rw [scale_relative,continued hx hy]
  exact (squeeze h (lower_mul (lower_inv hx.tail) hy.tail)
    (hu.mul hv hc) hh (by positivity)).bound

/-- The known record can be the exact prefix, including an initial
reference frame. No list depends measurably on a future choice of scale. -/
theorem terminal (h : ∀ x ∈ B, Join (F x) (P (v x)) (G x) (a (v x)))
    (hg : ∀ x ∈ B, Gap (a (v x)) t H) (hh : 0 ≤ H)
    (hu : ∀ x ∈ B, Bound (G x)⁻¹ C) (hv : ∀ x ∈ B, Bound (G x) C) (hc : 0 ≤ C) :
    MeshCounts.One B v (fun x ↦ mesh t (F x)) (price d (1+H*(d*(C*C)))) := by
  refine one (by positivity) (fun x hx ↦ scale_lower t (output_lower (h x hx))) ?_
  intro x hx y hy e
  have h₁ := h y hy
  rw [← e] at h₁
  exact at_end (h x hx) h₁ (hg x hx) hh (hu x hx) (hv y hy) hc

end Endpoint

end FlagTiles
end
