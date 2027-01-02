module
public import TriplePrice.PairedAnchors

/-!
# Error bounds for a complete pinned segment

The input record contains the two descriptions of the actual prefix
minima (general arrows and designated anchors). No continuity, convergence
of heights, slope inequalities or prescribed bound on a velocity is used.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile

open Finset Pin

variable {K I D : Type*} [Field K] [Fintype I] [Fintype D]
variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    [∀ i, OrderTop (A i)]
variable {r : D → Type*} [∀ a, Fintype (r a)] [∀ a, DecidableEq (r a)]

/-- Numerical data of an interpolated trial in common splitting coordinates. -/
structure Trace (w : Value K) (e : D × Bool → I)
    (h x y : (i : I) → A i → ℝ) (b d : (a : D) → r a → ℝ) where
  M : (a : D × Bool) → Matrix (r a.1) (r a.1) K
  o : (a : D × Bool) → Fin (Fintype.card (r a.1)) ≃ A (e a)
  P : (i : I) → Arrow K (A i)
  z : ℝ → (i : I) → A i → ℝ
  sorted : ∀ t, 0 < t → t ≤ 1 → ∀ i, Monotone (z t i)
  supports : ∀ t, 0 < t → t ≤ 1 → supported h x (z t)
  last : z 1 = y
  atZero : ∀ i, (P i).read w 0 (x i)
  along : ∀ t, 0 < t → t ≤ 1 → ∀ i, (P i).read w t (z t i)
  anchorZero : ∀ a, Reads w (M a) (oriented b a) (o a) (x (e a))
  anchors : ∀ t, 0 < t → t ≤ 1 → ∀ a,
    Reads w (M a) (line (oriented b a) (oriented d a) t) (o a) (z t (e a))

variable {w : Value K} {e : D × Bool → I}
    {h x y : (i : I) → A i → ℝ} {b d : (a : D) → r a → ℝ}

theorem Trace.estimates (T : Trace w e h x y b d) (he : Function.Injective e)
    (hh : ∀ i j, 1 ≤ h i j) (hx : ∀ i, Monotone (x i))
    {δ : ℝ} (hδ : defect h x y ≤ δ) :
    (∀ a j, |d a j| ≤ δ) ∧
    ∀ i j, initialSum (x i) j - δ ≤ initialSum (y i) j := by
  have hy : supported h x y := T.last ▸ T.supports 1 zero_lt_one le_rfl
  have hq (i : I) : (T.P i).read w 1 (y i) := by
    simpa only [T.last] using T.along 1 zero_lt_one le_rfl i
  constructor
  · have hd := paired_stability w e he T.M b d T.o T.P h x y T.z hh hx T.sorted
      T.supports T.atZero hq T.along T.anchorZero T.anchors
    intro a j
    have h₁ : |d a j| ≤ ∑ k, |d a k| :=
      single_le_sum (fun k _ => abs_nonneg (d a k)) (mem_univ j)
    have h₂ : ∑ k, |d a k| ≤ ∑ i, ∑ k, |d i k| :=
      single_le_sum (f := fun i => ∑ k, |d i k|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)
    unfold defect at hd hδ
    linarith only [hd, h₁, h₂, hδ, abs_nonneg (d a j)]
  · have ha := pinning h x y hh hx hy
    intro i j
    have h₁ : initialSum (x i) j - initialSum (y i) j ≤ ∑ k, |x i k - y i k| := by
      unfold initialSum
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro k _
      by_cases hk : k ≤ j
      · simpa [hk] using le_abs_self (x i k - y i k)
      simp [hk]
    have h₂ : ∑ k, |x i k - y i k| ≤ ∑ a, ∑ k, |x a k - y a k| :=
      single_le_sum (f := fun a => ∑ k, |x a k - y a k|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    unfold defect at hδ
    linarith only [ha, h₁, h₂, hδ]

end TriplePrice.Profile
