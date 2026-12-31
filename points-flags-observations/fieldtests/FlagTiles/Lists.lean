import FlagTiles.Diameter

/-! # A conditional list and its sampled information price -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Numbers

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {Ω : Type*} {F : Ω → Frame d} {B : Set Ω}

lemma inflation_nn (d : ℕ) : 0 ≤ inflation d := by
  unfold inflation diameter size
  positivity

def price (d : ℕ) (C : ℝ) := (d:ℝ)^2 * log (2*inflation d*C+3)

lemma count_size (a : Label d) (hc : 0 ≤ C) :
    ((around a ⌈inflation d*C⌉₊).card:ℝ) ≤ exp (price d C) := by
  have hp := inflation_nn d
  have he : price d C = log ((2*inflation d*C+3)^(d^2)) := by
    rw [price,log_pow,Nat.cast_pow]
  rw [he,exp_log (by positivity)]
  refine (Nat.cast_le.mpr (around_size a _)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by
    linarith only [Nat.ceil_lt_add_one (mul_nonneg hp hc)]) _

lemma price_le (hc : 1 ≤ C) :
    price d C ≤ price d 1 + (d:ℝ)^2 * log C := by
  have hp := inflation_nn d
  have h : 0 < C := zero_lt_one.trans_le hc
  unfold price
  rw [← mul_add,← Real.log_mul (by positivity) h.ne']
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (by linarith only [hc])) (sq_nonneg _)

theorem list (hc : 0 ≤ C)
    (hx : ∀ x ∈ B, CutRecovery.Lower (F x))
    (h : ∀ x ∈ B, ∀ y ∈ B, Bound ((F x)⁻¹ * F y) C) :
    ∃ s : Finset (Label d), (s.card:ℝ) ≤ exp (price d C) ∧ ∀ x ∈ B, label (F x) ∈ s := by
  by_cases hb : B.Nonempty
  · obtain ⟨x,hx'⟩ := hb
    refine ⟨_,count_size (label (F x)) hc,fun y hy ↦ around_mem ?_⟩
    exact (anchors (hx x hx') (hx y hy) (h x hx' y hy) hc).mono (Nat.le_ceil _)
  · exact ⟨∅,by simp [le_of_lt (exp_pos _)],fun x hx' ↦ (hb ⟨x,hx'⟩).elim⟩

end Numbers

section Menus

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {Ω : Type*} {F : Ω → Frame d} {B : Set Ω}
variable {Y₀ V : Type*} {v : Ω → Y₀} {R : Ω → V}

theorem one (hc : 0 ≤ C) (hx : ∀ x ∈ B, CutRecovery.Lower (F x))
    (h : ∀ x ∈ B, ∀ y ∈ B, v x = v y → Bound ((F x)⁻¹ * F y) C) :
    MeshCounts.One B v (fun x ↦ label (F x)) (price d C) := by
  intro u
  obtain ⟨s,hs,hm⟩ := list hc (B := {x | v x = u} ∩ B) (F := F) (fun x hx' ↦ hx x hx'.2)
    (fun x hx' y hy ↦ h x hx'.2 y hy.2 (Eq.trans hx'.1 (Eq.symm hy.1)))
  exact ⟨s,hs,fun x hx' he ↦ hm x ⟨he,hx'⟩⟩

theorem conditional (hc : 0 ≤ C) (hx : ∀ x ∈ B, CutRecovery.Lower (F x))
    (h : ∀ x ∈ B, ∀ y ∈ B, v x = v y → R x = R y → Bound ((F x)⁻¹ * F y) C) :
    MeshCounts.On B v R (fun x ↦ label (F x)) (price d C) := by
  intro u r
  obtain ⟨s,hs,hm⟩ := list hc (B := ({x | v x = u} ∩ B) ∩ {x | R x = r}) (F := F)
    (fun x hx' ↦ hx x hx'.1.2) (fun x hx' y hy ↦ h x hx'.1.2 y hy.1.2
      (Eq.trans hx'.1.1 (Eq.symm hy.1.1)) (Eq.trans hx'.2 (Eq.symm hy.2)))
  exact ⟨s,hs,fun x hx' he ↦ hm x ⟨hx',he⟩⟩

variable [MeasurableSpace Ω] [Nonempty Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Y₀] [StandardBorelSpace Y₀] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Countable V]

theorem charge (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (hm : BorelFrame F) (hr : Measurable R) (hb : MeasurableSet B)
    (hc : 0 ≤ C) (hx : ∀ x ∈ B, CutRecovery.Lower (F x))
    (h : ∀ x ∈ B, ∀ y ∈ B, v x = v y → R x = R y → Bound ((F x)⁻¹ * F y) C) (t : ℝ) :
    μ {x | x ∈ B ∧ ¬Angular.extra (Angular.post μ v x) R (fun y ↦ label (F y)) x ≤
      price d C + t} ≤ mass (-t) :=
  MeshCounts.bound μ hv hb hr (label_m hm) (conditional hc hx h) t

end Menus

end FlagTiles
end
