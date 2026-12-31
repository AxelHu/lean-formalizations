import FlagWindows.Application

/-! # A row recursion for the right correction -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Pattern

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

/-- Only values strictly below the diagonal are used. -/
abbrev Pattern (d : ℕ) := Fin d → Fin d → Prop

variable {J I : Pattern d}

def Admissible (J : Pattern d) :=
  ∀ ⦃i k j⦄, k < i → j < k → ¬J i k → ¬J k j → ¬J i j

def blind (J : Pattern d) (A : Mat d) : Mat d :=
  Matrix.of (fun i j ↦ if j < i ∧ ¬J i j then A i j else 0)

lemma blind_at (J : Pattern d) (A : Mat d) (i j : Fin d) :
    blind J A i j = if j < i ∧ ¬J i j then A i j else 0 := rfl

lemma blind_bound (J : Pattern d) (A : Mat d) : ‖blind J A‖ ≤ ‖A‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j ↦ ?_
  rw [blind_at]
  split
  · exact ChartMove.entry A i j
  rw [norm_zero]
  exact norm_nonneg _

lemma blind_sub (J : Pattern d) (A B : Mat d) :
    blind J A - blind J B = blind J (A-B) := by
  ext i j
  simp only [Matrix.sub_apply,blind_at]
  split <;> simp

def adjust (J : Pattern d) (A T : Mat d) := 1 - blind J ((A-1)*T)

def sweep (J : Pattern d) (A : Mat d) : ℕ → Mat d
  | 0 => 1
  | n+1 => adjust J A (sweep J A n)

def correction (J : Pattern d) (A : Mat d) := sweep J A d

def project (J : Pattern d) (A : Mat d) := A * correction J A

lemma sub_zero_of_le (hx : CutRecovery.Lower X) (h : i ≤ k) : (X.val - 1) i k = 0 := by
  rcases h.eq_or_lt with he|he
  · rw [he,Matrix.sub_apply,hx.unit,Matrix.one_apply_eq,sub_self]
  rw [Matrix.sub_apply,hx.left _ _ he,Matrix.one_apply_ne he.ne,sub_self]

lemma above_equal (hx : CutRecovery.Lower X) (h : ∀ k < i, T k j = V k j) :
    ((X.val-1)*T) i j = ((X.val-1)*V) i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  rcases lt_or_ge k i with hk|hk
  · rw [h k hk]
  rw [sub_zero_of_le hx hk,zero_mul,zero_mul]

lemma earlier (J : Pattern d) (hx : CutRecovery.Lower X) (h : ∀ k < i, T k j = V k j) :
    adjust J X.val T i j = adjust J X.val V i j := by
  unfold adjust
  simp only [Matrix.sub_apply,blind_at,above_equal hx h]

end Pattern

section Fixed

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

lemma stable_row (J : Pattern d) (hx : CutRecovery.Lower X) (n : ℕ)
    (i j : Fin d) (hi : i.val < n) :
    sweep J X.val (n+1) i j = sweep J X.val n i j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    exact earlier J hx (T := sweep J X.val (n+1)) (V := sweep J X.val n)
      (fun k hk ↦ ih k (by omega))

/-- The correction is a fixed point after at most d sweeps. -/
theorem fixed (J : Pattern d) (hx : CutRecovery.Lower X) :
    adjust J X.val (correction J X.val) = correction J X.val := by
  ext i j
  exact stable_row J hx d i j i.isLt

lemma fixed_row (hx : CutRecovery.Lower X) (h : adjust J X.val T = T)
    (n : ℕ) (i j : Fin d) (hi : i.val < n) :
    sweep J X.val n i j = T i j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [sweep]
    exact (earlier J hx (V := T) (fun k hk ↦ ih k (by omega))).trans
      (congrArg (fun M : Mat d ↦ M i j) h)

theorem fixed_unique (hx : CutRecovery.Lower X) (h : adjust J X.val T = T) :
    correction J X.val = T := by
  ext i j
  exact fixed_row hx h d i j i.isLt

def Missing (J : Pattern d) (A : Mat d) :=
  up d A = 1 ∧ ∀ ⦃i j⦄, j < i → J i j → A i j = 0

def Chosen (J : Pattern d) (A : Mat d) :=
  up d A = 1 ∧ ∀ ⦃i j⦄, j < i → ¬J i j → A i j = 0

lemma adjust_missing (J : Pattern d) (A T : Mat d) : Missing J (adjust J A T) := by
  constructor
  · ext i j
    rw [up_at]
    split
    · rename_i h
      rw [adjust,Matrix.sub_apply,blind_at,if_neg fun he ↦ h.not_gt he.1,sub_zero]
    · rename_i h
      rw [Matrix.one_apply_ne (ne_of_gt (lt_of_not_ge h))]
  intro i j hj hJ
  rw [adjust,Matrix.sub_apply,blind_at,if_neg fun he ↦ he.2 hJ,sub_zero,Matrix.one_apply_ne hj.ne']

lemma missing (J : Pattern d) (hx : CutRecovery.Lower X) : Missing J (correction J X.val) :=
  (fixed J hx) ▸ (adjust_missing J X.val (correction J X.val))

end Fixed

end LocalTiles
end
