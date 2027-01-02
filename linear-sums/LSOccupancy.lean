import LSGrowth

/-! A local occupancy bound using two grids and no spacing assumption on the generators. -/
open Finset
open scoped Pointwise
noncomputable section
namespace LinearSums

def representative (X : Finset ℝ) (T : ℝ) (i : ℤ) : ℝ :=
  if h : ∃ x ∈ X, ⌊T*x⌋ = i then h.choose else 0

theorem representative_spec {X : Finset ℝ} {T : ℝ} {i : ℤ} (h : i ∈ grid T X) :
    representative X T i ∈ X ∧ ⌊T*representative X T i⌋ = i := by
  have he : ∃ x ∈ X, ⌊T*x⌋ = i := mem_image.mp h
  rw [representative, dif_pos he]
  exact he.choose_spec

theorem same_grid {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x - y| ≤ 1 := by
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  rw [h] at h₁ h₂
  apply abs_sub_le_iff.mpr
  constructor <;> linarith [Int.floor_le y, Int.lt_floor_add_one y]

theorem near_grid {d : ℤ} {x y : ℝ} (h : |x-y| ≤ (d:ℝ)) :
    ⌊x⌋ ≤ ⌊y⌋ + d := by
  apply Int.lt_add_one_iff.mp
  apply Int.floor_lt.mpr
  push_cast
  linarith [(abs_sub_le_iff.mp h).1, Int.lt_floor_add_one y]

theorem two_scales {R T x x' y y' : ℝ} (hR : 0 < R) (ht : R ≤ T)
    (h : ⌊T*(x+y)⌋ = ⌊T*(x'+y')⌋) (hd : |R*x-R*x'| ≤ 1) :
    |R*y - R*y'| ≤ 2 := by
  have hs : |R*((x+y)-(x'+y'))| ≤ 1 := by
    have hs := same_grid h
    rw [← mul_sub, abs_mul, abs_of_pos (hR.trans_le ht)] at hs
    rw [abs_mul,abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans hs
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp hd
  obtain ⟨h₃,h₄⟩ := abs_le.mp hs
  apply abs_sub_le_iff.mpr
  constructor <;> linarith

theorem decode {R T x x' y y' : ℝ} (hR : 0 < R) (ht : R ≤ T)
    (h : ⌊T*(x+y)⌋ = ⌊T*(x'+y')⌋) (hd : |R*x-R*x'| ≤ 1)
    (hy : ⌊R*y⌋ % 3 = ⌊R*y'⌋ % 3) :
    ⌊R*y⌋ = ⌊R*y'⌋ := by
  have hg : |R*y-R*y'| ≤ ((2:ℤ):ℝ) := by
    simpa using two_scales hR ht h hd
  have h₁ := near_grid hg
  rw [abs_sub_comm] at hg
  have h₂ := near_grid hg
  omega

theorem fixed_shift {T x x' y : ℝ} (h : ⌊T*(x+y)⌋ = ⌊T*(x'+y)⌋)
    (hx : ⌊T*x⌋ % 2 = ⌊T*x'⌋ % 2) : ⌊T*x⌋ = ⌊T*x'⌋ := by
  have hd : |T*x-T*x'| ≤ ((1:ℤ):ℝ) := by
    have h' := same_grid h
    rw [mul_add, mul_add, add_sub_add_right_eq_sub] at h'
    simpa using h'
  have h₁ := near_grid hd
  rw [abs_sub_comm] at hd
  have h₂ := near_grid hd
  omega

/-- Each fine occupied cell in a short interval may be translated by each
coarse occupied cell. Six tags suffice to decode these two cell indices. -/
theorem local_grid {E P : Finset ℝ} {T R : ℝ} (hR : 0 < R) (ht : R ≤ T)
    (hp : ∀ x ∈ P, ∀ y ∈ P, |R*x-R*y| ≤ 1) :
    count T P * count R E ≤ 6 * count T (P+E) := by
  let x := representative P T
  let y := representative E R
  let f := fun ij : ℤ × ℤ =>
    (⌊T*(x ij.1 + y ij.2)⌋, (ij.1 % 2, ij.2 % 3))
  let tags := (Icc 0 1 : Finset ℤ) ×ˢ (Icc 0 2 : Finset ℤ)
  have m : Set.MapsTo f ↑(grid T P ×ˢ grid R E) ↑(grid T (P+E) ×ˢ tags) := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    have hp' : x i ∈ P := (representative_spec hi).1
    have he' : y j ∈ E := (representative_spec hj).1
    refine mem_product.mpr ⟨mem_image.mpr ⟨x i+y j,
      mem_add.mpr ⟨_,hp',_,he',rfl⟩,rfl⟩,?_⟩
    change (i%2,j%3) ∈ tags
    simp only [tags,mem_product,mem_Icc]
    omega
  have inj : Set.InjOn f ↑(grid T P ×ˢ grid R E) := by
    rintro ⟨i,j⟩ h₁ ⟨p,q⟩ h₂ heq
    obtain ⟨hi,hj⟩ := mem_product.mp h₁
    obtain ⟨hp',hq⟩ := mem_product.mp h₂
    have hxi : x i ∈ P ∧ ⌊T*x i⌋ = i := representative_spec hi
    have hxp : x p ∈ P ∧ ⌊T*x p⌋ = p := representative_spec hp'
    have hyj : ⌊R*y j⌋ = j := (representative_spec hj).2
    have hyq : ⌊R*y q⌋ = q := (representative_spec hq).2
    simp only [f, Prod.mk.injEq] at heq
    have hjq := decode hR ht heq.1 (hp _ hxi.1 _ hxp.1)
      (by rw [hyj,hyq]; exact heq.2.2)
    rw [hyj,hyq] at hjq
    subst q
    have hip := fixed_shift heq.1 (by rw [hxi.2,hxp.2]; exact heq.2.1)
    rw [hxi.2,hxp.2] at hip
    exact Prod.ext hip rfl
  have hc := card_le_card_of_injOn f m inj
  have ht' : #tags = 6 := by simp [tags,Int.card_Icc]
  rw [card_product,card_product,ht',mul_comm _ 6] at hc
  exact hc

theorem uniform_local {E P : Finset ℝ} {n : ℕ} (hE : Small E n) (hi : P ⊆ E)
    {T R : ℝ} (hR : 0 < R) (ht : R ≤ T)
    (hp : ∀ x ∈ P, ∀ y ∈ P, |R*x-R*y| ≤ 1) :
    count T P * count R E ≤ 12 * 2^n * count T E := by
  obtain ⟨S,hS,hs⟩ := hE.cover
  have hsub : P + E ⊆ E + S := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    exact hs (mem_add.mpr ⟨x,hi hx,y,hy,rfl⟩)
  calc
    _ ≤ 6 * count T (P+E) := local_grid hR ht hp
    _ ≤ 6 * (2 * count T E * S.card) := Nat.mul_le_mul_left _
      ((count_mono T hsub).trans (shift_cover _ _ _))
    _ ≤ 6 * (2 * count T E * 2^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS)
    _ = _ := by ring

end LinearSums
