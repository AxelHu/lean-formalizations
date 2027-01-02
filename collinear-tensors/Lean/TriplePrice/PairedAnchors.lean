module
public import TriplePrice.AnchorStability

/-!
# Stability from physical minors with both anchor directions

A single path of splitting weights can involve repeated spaces, cycles and
rectangular arrows. Its raw input here is the fixed matrix of each arrow and
the constant and linear coefficients of its row and column weights.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile

open Finset Pin
variable {K J : Type*} [Field K]

structure Arrow (K J : Type*) where
  rows : Type
  cols : Type
  M : Matrix rows cols K
  src : cols → ℝ
  dst : rows → ℝ
  ds : cols → ℝ
  dt : rows → ℝ
  size : J → ℕ

def Arrow.test (P : Arrow K J) (w : Value K) (t : ℝ) {k : ℕ}
    (r : Fin k → P.rows) (s : Fin k → P.cols) :=
  w.v (P.M.submatrix r s).det +
    (∑ i, line P.src P.ds t (s i)) - ∑ i, line P.dst P.dt t (r i)

theorem Arrow.affine (P : Arrow K J) (w : Value K) (t : ℝ) {k : ℕ}
    (r : Fin k → P.rows) (s : Fin k → P.cols) :
    P.test w t r s = (1-t) * P.test w 0 r s + t * P.test w 1 r s := by
  simp only [test, line, sum_add_distrib, ← mul_sum]
  ring

variable [Fintype J] [LinearOrder J]

def Arrow.read (P : Arrow K J) (w : Value K) (t : ℝ) (x : J → ℝ) :=
  ∀ j, (∃ (r : Fin (P.size j) → P.rows) (s : Fin (P.size j) → P.cols),
      (P.M.submatrix r s).det ≠ 0 ∧ initialSum x j = P.test w t r s) ∧
    ∀ (r : Fin (P.size j) → P.rows) (s : Fin (P.size j) → P.cols),
      (P.M.submatrix r s).det ≠ 0 → initialSum x j ≤ P.test w t r s

theorem Arrow.segment {P : Arrow K J} {w : Value K} {x y z : J → ℝ} {t : ℝ}
    (hx : P.read w 0 x) (hy : P.read w 1 y)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hz : P.read w t z) : Segment x y z t := by
  intro j
  obtain ⟨r, s, hn, he⟩ := (hz j).1
  rw [he, P.affine]
  exact add_le_add (mul_le_mul_of_nonneg_left ((hx j).2 r s hn) (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left ((hy j).2 r s hn) ht)

variable {I D : Type*} [Fintype I] [Fintype D]
variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    [∀ i, OrderTop (A i)]
variable {r : D → Type*} [∀ a, Fintype (r a)] [∀ a, DecidableEq (r a)]

def oriented (d : (a : D) → r a → ℝ) (a : D × Bool) (j : r a.1) : ℝ :=
  if a.2 then -d a.1 j else d a.1 j

/-- The input is the same positive support as for the pinning lemma, along
with physical minor descriptions in common coordinates. For reverse anchors
use the transpose, so that only the target weights move. -/
theorem paired_stability (w : Value K) (e : D × Bool → I) (he : Function.Injective e)
    (M : (a : D × Bool) → Matrix (r a.1) (r a.1) K)
    (b d : (a : D) → r a → ℝ)
    (o : (a : D × Bool) → Fin (Fintype.card (r a.1)) ≃ A (e a))
    (P : (i : I) → Arrow K (A i))
    (h x y : (i : I) → A i → ℝ) (z : ℝ → (i : I) → A i → ℝ)
    (hh : ∀ i j, 1 ≤ h i j) (hx : ∀ i, Monotone (x i))
    (hz : ∀ t, 0 < t → t ≤ 1 → ∀ i, Monotone (z t i))
    (hs : ∀ t, 0 < t → t ≤ 1 → supported h x (z t))
    (hp : ∀ i, (P i).read w 0 (x i))
    (hq : ∀ i, (P i).read w 1 (y i))
    (hr : ∀ t, 0 < t → t ≤ 1 → ∀ i, (P i).read w t (z t i))
    (ha : ∀ a, Reads w (M a) (oriented b a) (o a) (x (e a)))
    (hb : ∀ t, 0 < t → t ≤ 1 → ∀ a,
      Reads w (M a) (line (oriented b a) (oriented d a) t) (o a) (z t (e a))) :
    2 * (∑ a, ∑ j, |d a j|) ≤ defect h x y := by
  have ht := pinned_stability (r := fun a : D × Bool => r a.1)
    (s := fun a : D × Bool => r a.1)
    w e he M (oriented b) (oriented d) o h x y z hh hx hz hs
    (fun t ht hu i => Arrow.segment (hp i) (hq i) ht.le hu (hr t ht hu i)) ha hb
  rw [Fintype.sum_prod_type] at ht
  simpa [Fintype.sum_bool, oriented, sum_add_distrib, two_mul] using ht

end TriplePrice.Profile
