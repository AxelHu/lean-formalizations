import FlagTiles.Shears

/-! # Coordinate bounds on the fractional part and its inverse -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Bounds

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset

def Bound (X : Frame d) (C : ℝ) := ∀ i j, |X.val i j| ≤ C

lemma Bound.mono (h : Bound X C) (h' : C ≤ D) : Bound X D :=
  fun i j ↦ (h i j).trans h'

lemma Bound.mul (h : Bound X C) (g : Bound Y D) (hc : 0 ≤ C) :
    Bound (X*Y) (d*(C*D)) := by
  intro i j
  rw [Units.val_mul,Matrix.mul_apply]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ ↦ C*D)
    (fun k _ ↦ by rw [abs_mul]; exact mul_le_mul (h i k) (g k j) (abs_nonneg _) hc)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))

lemma bounded (hz : CutRecovery.Lower Z) (h : Box Z) : Bound Z 1 := by
  intro i j
  rcases lt_trichotomy i j with hij|hij|hij
  · rw [hz.left i j hij,abs_zero]
    exact zero_le_one
  · subst j
    rw [hz.unit,abs_one]
  · rw [abs_of_nonneg (h i j hij).1]
    exact (h i j hij).2.le

lemma solve_row (hz : CutRecovery.Lower Z) (i j : Fin d) :
    Z.inv i j = (1 : Atlas.Square (Fin d)) i j -
      ∑ k ∈ univ.erase i, Z.val i k * Z.inv k j := by
  have he : (Z.val * Z.inv) i j = (1 : Atlas.Square (Fin d)) i j :=
    congrArg (fun M ↦ M i j) Z.val_inv
  rw [Matrix.mul_apply,← sum_erase_add _ _ (mem_univ i),hz.unit,one_mul] at he
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he)

end Bounds

section Inverse

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset

def size (d : ℕ) : ℝ := (1+(d:ℝ))^d

lemma size_ge (d : ℕ) : 1 ≤ size d :=
  one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))

lemma inverse_rows (hz : CutRecovery.Lower Z) (h : Box Z) (n : ℕ) :
    ∀ i j, i.val < n → |Z.inv i j| ≤ (1+(d:ℝ))^n := by
  induction n with
  | zero => exact fun _ _ hi ↦ (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    intro i j hi
    let c : ℝ := (1+(d:ℝ))^n
    have hc : 1 ≤ c := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have h₁ : |(1 : Atlas.Square (Fin d)) i j| ≤ 1 := by
      by_cases he : i = j
      · rw [he,Matrix.one_apply_eq,abs_one]
      · rw [Matrix.one_apply_ne he,abs_zero]
        exact zero_le_one
    have h₂ (k : Fin d) (hk : k ∈ univ.erase i) : |Z.val i k * Z.inv k j| ≤ c := by
      rcases lt_or_gt_of_ne (mem_erase.mp hk).1 with hl|hl
      · rw [abs_mul]
        exact (mul_le_mul (bounded hz h i k) (ih k j (lt_of_lt_of_le hl (Nat.le_of_lt_succ hi)))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul c)
      rw [hz.left i k hl,zero_mul,abs_zero]
      exact zero_le_one.trans hc
    have hs := (sum_le_sum h₂)
    rw [sum_const,nsmul_eq_mul] at hs
    have hd : ((univ.erase i).card:ℝ) ≤ d := by
      exact_mod_cast (card_le_univ (univ.erase i)).trans_eq (Fintype.card_fin d)
    rw [solve_row hz,pow_succ]
    refine (abs_sub _ _).trans (le_trans (add_le_add h₁
      ((abs_sum_le_sum_abs _ _).trans (hs.trans (mul_le_mul_of_nonneg_right hd
        (zero_le_one.trans hc))))) ?_)
    change 1 + d*c ≤ c*(1+d)
    linarith only [hc]

theorem inverse_bound (hz : CutRecovery.Lower Z) (h : Box Z) : Bound Z⁻¹ (size d) :=
  fun i j ↦ inverse_rows hz h d i j i.isLt

end Inverse

end FlagTiles
end
