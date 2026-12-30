import JoinLoss
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Reading the first of two factors from all exterior sizes.
We separate the singular frame estimates (the inputs here) from
the comparison. Only the left frame of the common product is used.
-/

noncomputable section
namespace FlagRecovery.Block
open Finset

variable {G I : Type*} [Group G]

/-- previous j is the (j-1)-st exterior log norm. The central values
are arbitrary and can vary with the place. -/
structure Profile (G I : Type*) [Group G] where
  indices : Finset I
  ext : I → Weight G
  previous : I → G → ℝ
  target : I → ℝ
  preceding : I → ℝ

namespace Profile
variable (p : Profile G I)

def stretch (x : G) (i : I) := (p.ext i).log x - p.previous i x

def deviation (x : G) (i : I) :=
  |(p.ext i).log x - p.target i| + |p.previous i x - p.preceding i|

def expense (x z : G) : ℝ :=
  ∑ i ∈ p.indices, ((p.ext i).loss x z + p.deviation x i)

theorem dev_nonneg (x : G) (i : I) : 0 ≤ p.deviation x i :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem expense_nonneg (x z : G) : 0 ≤ p.expense x z :=
  sum_nonneg fun i _ => add_nonneg ((p.ext i).nonneg _ _) (p.dev_nonneg x i)

theorem single (x z : G) {i : I} (hi : i ∈ p.indices) :
    (p.ext i).loss x z + p.deviation x i ≤ p.expense x z :=
  single_le_sum (f := fun j => (p.ext j).loss x z + p.deviation x j)
    (fun j _ => add_nonneg ((p.ext j).nonneg _ _) (p.dev_nonneg x j)) hi

theorem diff (x y : G) (i : I) :
    p.stretch x i - p.stretch y i ≤ p.deviation x i + p.deviation y i := by
  unfold stretch deviation
  linarith only [le_abs_self ((p.ext i).log x - p.target i),
    neg_le_abs (p.previous i x - p.preceding i),
    neg_le_abs ((p.ext i).log y - p.target i),
    le_abs_self (p.previous i y - p.preceding i)]

end Profile

/-- The diagonal acts on the right, scaling column i by the i-th
singular value. 'restriction' is the bound on column i obtained
from the volume of the first i columns. 'adjugate' is the
determinant-one inverse estimate for the normalized frame. -/
structure Frames (p : Profile G I) where
  norm : Weight G
  diag : G → G
  left : G → G
  col : G → I → ℝ
  error : ℝ
  error_nn : 0 ≤ error
  degree : ℝ
  degree_nn : 0 ≤ degree
  columns : ∀ U x, ∃ i ∈ p.indices,
    norm.log (U * diag x) ≤ error + col U i + p.stretch x i
  restriction : ∀ x z i, i ∈ p.indices →
    col (x⁻¹ * left (x*z)) i ≤
      (p.ext i).log z - (p.ext i).log (x*z) + p.previous i x
  quotient : ∀ x y, ∃ i ∈ p.indices,
    norm.log ((diag x)⁻¹ * diag y) ≤ p.stretch y i - p.stretch x i
  adjugate : ∀ x f, norm.log ((x⁻¹ * left f * diag x)⁻¹) ≤
    degree * norm.log (x⁻¹ * left f * diag x)

namespace Frames
variable {p : Profile G I} (r : Frames p)

def aligned (x f : G) := x⁻¹ * r.left f * r.diag x

theorem column_bound (x z : G) :
    r.norm.log (r.aligned x (x*z)) ≤ r.error + p.expense x z := by
  obtain ⟨i,hi,top⟩ := r.columns (x⁻¹ * r.left (x*z)) x
  have sm := p.single x z hi
  have h := r.restriction x z i hi
  unfold Weight.loss at sm
  unfold Profile.stretch at top
  unfold aligned
  linarith only [top, h, sm, p.dev_nonneg x i]

theorem diagonal_bound (x z y t : G) :
    r.norm.log ((r.diag x)⁻¹ * r.diag y) ≤ p.expense x z + p.expense y t := by
  obtain ⟨i,hi,h⟩ := r.quotient x y
  linarith only [h,p.diff y x i,p.single x z hi,p.single y t hi,
    (p.ext i).nonneg x z,(p.ext i).nonneg y t]

theorem cancel (x y f : G) :
    r.aligned x f * ((r.diag x)⁻¹ * r.diag y) * (r.aligned y f)⁻¹ = x⁻¹*y := by
  unfold aligned
  simp [mul_assoc]

theorem read_left {x z y t : G} (same : x*z = y*t) :
    max (r.norm.log (x⁻¹*y)) 0 ≤
      (r.degree+2) * (r.error + p.expense x z + p.expense y t) := by
  have first := r.column_bound x z
  have second := r.column_bound y t
  rw [← same] at second
  have inv := (r.adjugate y (x*z)).trans
    (mul_le_mul_of_nonneg_left second r.degree_nn)
  have u := r.norm.subadd (r.aligned x (x*z)) ((r.diag x)⁻¹ * r.diag y)
  have v := r.norm.subadd (r.aligned x (x*z) * ((r.diag x)⁻¹ * r.diag y))
    (r.aligned y (x*z))⁻¹
  rw [r.cancel] at v
  change r.norm.log (r.aligned y (x*z))⁻¹ ≤ _ at inv
  have p1 := p.expense_nonneg x z
  have p2 := p.expense_nonneg y t
  apply max_le
  · linarith only [u,v,inv,first,r.diagonal_bound x z y t,
      r.error_nn, p2, mul_nonneg r.degree_nn p1]
  · exact mul_nonneg (by linarith only [r.degree_nn])
      (add_nonneg (add_nonneg r.error_nn p1) p2)

end Frames
end FlagRecovery.Block
