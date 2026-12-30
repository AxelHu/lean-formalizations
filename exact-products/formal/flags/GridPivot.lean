import GridScores

/-!
At a switch both scores can be used. A finite version of the
closed-cover argument that keeps both endpoints at a jump.
-/

noncomputable section
namespace FlagRecovery.Lag
open Finset

theorem meet (breaks : Finset ℝ) (x y : ℝ → ℝ)
    {a b z : ℝ} (ha : a ∈ breaks) (hb : b ∈ breaks)
    (ab : a ≤ b) (left : x a < z) (right : y b < z)
    (joint : ∀ r, a ≤ r → r ≤ b → z+z ≤ x r + y r)
    (constant : ∀ p u r : ℝ, p < u → u < r →
      (∀ k ∈ breaks, k ≤ p ∨ r ≤ k) → x u = x p ∧ y u = y r) :
    ∃ r, a ≤ r ∧ r ≤ b ∧ z ≤ x r ∧ z ≤ y r := by
  let good := breaks.filter fun r => a ≤ r ∧ z ≤ x r
  have bg : b ∈ good := mem_filter.mpr ⟨hb,ab,by linarith only [joint b ab le_rfl,right]⟩
  let r := good.min' ⟨b,bg⟩
  obtain ⟨_,ar,zr⟩ := mem_filter.mp (show r ∈ good from min'_mem _ _)
  have rb : r ≤ b := min'_le _ _ bg
  have strict : a < r := ar.lt_of_ne (fun e => left.not_ge (e.symm ▸ zr))
  let prev := breaks.filter fun v => v < r
  have ap : a ∈ prev := mem_filter.mpr ⟨ha,strict⟩
  let p := prev.max' ⟨a,ap⟩
  have le : a ≤ p := le_max' _ _ ap
  obtain ⟨pk,pr⟩ := mem_filter.mp (show p ∈ prev from max'_mem _ _)
  have low : x p < z := by
    by_contra! high
    have pg : p ∈ good := mem_filter.mpr ⟨pk,le,high⟩
    exact pr.not_ge (min'_le _ _ pg)
  have gap : ∀ k ∈ breaks, k ≤ p ∨ r ≤ k := by
    intro k hk
    rcases lt_or_ge k r with less | more
    · exact Or.inl (le_max' prev k (mem_filter.mpr ⟨hk,less⟩))
    exact Or.inr more
  obtain ⟨u,pu,ur⟩ := exists_between pr
  obtain ⟨xu,yu⟩ := constant p u r pu ur gap
  refine ⟨r,ar,rb,zr,?_⟩
  linarith only [joint u (le.trans pu.le) (ur.le.trans rb),xu,yu,low]

def breaks (s t : ℕ → ℝ) (b d : ℕ) :=
  ((range b) ×ˢ (range d)).image (fun ij => t ij.2 - s ij.1)

theorem occurs {s t : ℕ → ℝ} {b d i j : ℕ} (hi : i < b) (hj : j < d) :
    t j - s i ∈ breaks s t b d :=
  mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,rfl⟩

theorem same_depth {s t : ℕ → ℝ} {b d i : ℕ} (hi : i < b)
    {p u : ℝ} (le : p ≤ u)
    (empty : ∀ k ∈ breaks s t b d, k ≤ u → k ≤ p) :
    depth s t d u i = depth s t d p i := by
  refine le_antisymm ?_ (depth_le le)
  unfold depth
  apply card_le_card
  intro j hj
  obtain ⟨inside,ok⟩ := mem_filter.mp hj
  have hit : t j - s i ∈ breaks s t b d := occurs hi (mem_range.mp inside)
  have early := empty _ hit (by linarith only [ok])
  exact mem_filter.mpr ⟨inside,by linarith only [early]⟩

theorem same_score {s t : ℕ → ℝ} {a b d : ℕ} {h : Grid} {q p u : ℝ}
    (le : p ≤ u) (empty : ∀ k ∈ breaks s t b d, k ≤ u → k ≤ p) :
    score h a b q (depth s t d u) = score h a b q (depth s t d p) := by
  unfold score bill
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [same_depth (mem_Ico.mp hi).2 le empty]

theorem opposite {s t : ℕ → ℝ} {b d : ℕ} {k : ℝ} (hk : k ∈ breaks t s d b) :
    -k ∈ breaks s t b d := by
  obtain ⟨⟨j,i⟩,both,rfl⟩ := mem_image.mp hk
  obtain ⟨hj,hi⟩ := mem_product.mp both
  simpa only [neg_sub] using
    (occurs (s := s) (t := t) (mem_range.mp hi) (mem_range.mp hj))

end FlagRecovery.Lag
