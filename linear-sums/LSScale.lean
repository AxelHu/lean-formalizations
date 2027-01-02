import LSGrid

/-! Dilation and bounded changes of the grid scale. -/
open Finset
open scoped Pointwise
noncomputable section

namespace LinearSums

def dil (a : ℝ) (X : Finset ℝ) : Finset ℝ := X.image (fun x => a*x)

def width (a : ℝ) : ℕ := ⌈|a|⌉₊ + 1

theorem width_bound (a : ℝ) : |a| + 1 ≤ (width a : ℝ) := by
  unfold width
  push_cast
  exact add_le_add_left (Nat.le_ceil _) _

theorem scale_carry (a x : ℝ) :
    ⌊a*x⌋ - ⌊a*(⌊x⌋ : ℝ)⌋ ∈ Icc (-(width a : ℤ)) (width a : ℤ) := by
  have hf : |x - (⌊x⌋ : ℝ)| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
  have g : |a*x - a*(⌊x⌋ : ℝ)| ≤ |a| := by
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hf
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp g
  have h₃ := Int.floor_le (a*x)
  have h₄ := Int.lt_floor_add_one (a*x)
  have h₅ := Int.floor_le (a*(⌊x⌋ : ℝ))
  have h₆ := Int.lt_floor_add_one (a*(⌊x⌋ : ℝ))
  have h : |(⌊a*x⌋ : ℝ) - (⌊a*(⌊x⌋ : ℝ)⌋ : ℝ)| ≤ (width a : ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith [width_bound a], by linarith [width_bound a]⟩
  rw [mem_Icc]
  exact_mod_cast abs_le.mp h

def dilCost (a : ℝ) := (Icc (-(width a : ℤ)) (width a : ℤ)).card

theorem dilCost_pos (a : ℝ) : 0 < dilCost a := by
  apply card_pos.mpr
  exact ⟨0, mem_Icc.mpr ⟨by simp, by simp⟩⟩

theorem count_dil (a T : ℝ) (X : Finset ℝ) :
    count T (dil a X) ≤ count T X * dilCost a := by
  let H := (grid T X).image (fun z : ℤ => ⌊a*(z : ℝ)⌋)
  have inc : grid T (dil a X) ⊆ H + Icc (-(width a : ℤ)) (width a : ℤ) := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    apply mem_add.mpr
    refine ⟨⌊a*(⌊T*x⌋ : ℝ)⌋, mem_image_of_mem _ (mem_image_of_mem _ hx),
      _, scale_carry a (T*x), ?_⟩
    rw [mul_left_comm T a x]
    omega
  exact (card_le_card inc).trans (card_add_le.trans
    (Nat.mul_le_mul_right _ card_image_le))

theorem dil_add (a : ℝ) (X Y : Finset ℝ) : dil a (X + Y) = dil a X + dil a Y := by
  ext t
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hw
    exact mem_add.mpr ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, (mul_add a x y).symm⟩
  · intro h
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨x+y, mem_add.mpr ⟨x,hx,y,hy,rfl⟩, mul_add a x y⟩

theorem dil_zero_set (a : ℝ) : dil a 0 = 0 := by
  change (({0} : Finset ℝ).image (fun x => a*x)) = {0}
  simp

theorem dil_comp (x y : ℝ) (S : Finset ℝ) :
    dil x (dil y S) = dil (x*y) S := by
  simp only [dil, image_image, Function.comp_def, mul_assoc]

theorem dil_one (S : Finset ℝ) : dil 1 S = S := by simp [dil]

theorem count_dil_lower (T a : ℝ) (ha : a ≠ 0) (X : Finset ℝ) :
    count T X ≤ count T (dil a X) * dilCost a⁻¹ := by
  have h := count_dil a⁻¹ T (dil a X)
  rw [dil_comp, inv_mul_cancel₀ ha, dil_one] at h
  exact h

end LinearSums
