import FlagTiles.Bounds
import FlagTiles.Labels

/-! # From relative diameter to the number of integer shifts -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Offsets

open Finset
variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {a b : Label d}

def offset (a b : Label d) := entries (a.frame⁻¹ * b.frame)

lemma offset_injective (a : Label d) : Function.Injective (offset a) := by
  intro p q hp
  have he := (a.integral.inv.mul p.integral).whole.eq
    (a.integral.inv.mul q.integral).whole hp
  exact Label.ext (mul_left_cancel he)

def cube (d n : ℕ) : Finset (Fin d → Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ Finset.Icc (-(n:ℤ)) n

lemma cube_size (d n : ℕ) : (cube d n).card = (2*n+1)^(d^2) := by
  have he : ((n:ℤ)+1- -n).toNat = 2*n+1 := by omega
  simp only [cube,Fintype.card_piFinset,Int.card_Icc,he,prod_const,
    card_univ,Fintype.card_fin,pow_two,pow_mul]

def around (a : Label d) (n : ℕ) :=
  (cube d n).image (Function.invFun (offset a))

lemma around_size (a : Label d) (n : ℕ) : (around a n).card ≤ (2*n+1)^(d^2) :=
  card_image_le.trans_eq (cube_size d n)

lemma around_mem {n : ℕ} (h : ∀ i j, |(a.frame⁻¹ * b.frame).val i j| ≤ (n:ℝ)) :
    b ∈ around a n := by
  refine mem_image.mpr ⟨offset a b,?_,Function.leftInverse_invFun (offset_injective a) b⟩
  refine Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mpr fun j ↦
    mem_Icc.mpr (abs_le.mp ?_)
  apply (Int.cast_le (R := ℝ)).mp
  rw [Int.cast_abs,offset,(a.integral.inv.mul b.integral).whole.exact,Int.cast_natCast]
  exact h i j

end Offsets

section Diameter

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset

def diameter (d : ℕ) := (d:ℝ) * size d

def inflation (d : ℕ) := (d:ℝ) * diameter d

lemma same (hx : CutRecovery.Lower X) (hy : CutRecovery.Lower Y)
    (he : label X = label Y) : Bound (X⁻¹ * Y) (diameter d) := by
  have h := (inverse_bound (rest_lower hx) (fractional hx)).mul
    (bounded (rest_lower hy) (fractional hy)) (zero_le_one.trans (size_ge d))
  have e : (rest X)⁻¹ * rest Y = X⁻¹ * Y := by simp [rest,he,mul_assoc]
  simpa only [e,mul_one,diameter] using h

lemma anchors (hx : CutRecovery.Lower X) (hy : CutRecovery.Lower Y)
    (h : Bound (X⁻¹ * Y) C) (hc : 0 ≤ C) :
    Bound ((label X).frame⁻¹ * (label Y).frame) (inflation d*C) := by
  have he : rest X * (X⁻¹ * Y) * (rest Y)⁻¹ = (label X).frame⁻¹ * (label Y).frame := by
    simp [rest,mul_assoc]
  have ha := ((bounded (rest_lower hx) (fractional hx)).mul h zero_le_one).mul
    (inverse_bound (rest_lower hy) (fractional hy)) (by positivity)
  rw [he] at ha
  exact ha.mono (by unfold inflation diameter; exact le_of_eq (by ring))

end Diameter

end FlagTiles
end
