import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Grid counting and the additive triangle at any frequency. -/
open Finset
open scoped Pointwise
noncomputable section

namespace LinearSums

def grid (T : ℝ) (S : Finset ℝ) : Finset ℤ := S.image (fun x => ⌊T * x⌋)

def count (T : ℝ) (S : Finset ℝ) : ℕ := (grid T S).card

theorem count_pos {S : Finset ℝ} (T : ℝ) (h : S.Nonempty) : 0 < count T S :=
  card_pos.mpr (h.image _)

theorem count_mono {X Y : Finset ℝ} (T : ℝ) (h : X ⊆ Y) :
    count T X ≤ count T Y :=
  card_le_card (image_mono (fun x => ⌊T * x⌋) h)

theorem carry (a b : ℝ) : ⌊a + b⌋ - (⌊a⌋ + ⌊b⌋) ∈ ({0, 1} : Finset ℤ) := by
  have h : ⌊a⌋ + ⌊b⌋ ≤ ⌊a + b⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact add_le_add (Int.floor_le a) (Int.floor_le b)
  have g : ⌊a + b⌋ < ⌊a⌋ + ⌊b⌋ + 2 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one a, Int.lt_floor_add_one b]
  simp only [mem_insert, mem_singleton]
  omega

theorem grid_add (T : ℝ) (X Y : Finset ℝ) :
    grid T (X + Y) ⊆ grid T X + grid T Y + ({0, 1} : Finset ℤ) := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp ht
  rw [mul_add]
  apply mem_add.mpr
  refine ⟨_, mem_add.mpr ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, rfl⟩,
    _, carry (T*x) (T*y), ?_⟩
  omega

theorem add_grid (T : ℝ) (X Y : Finset ℝ) :
    grid T X + grid T Y ⊆ grid T (X + Y) - ({0, 1} : Finset ℤ) := by
  intro z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  apply mem_sub.mpr
  refine ⟨⌊T * (x + y)⌋, mem_image_of_mem _ (mem_add.mpr ⟨x,hx,y,hy,rfl⟩),
    _, carry (T*x) (T*y), ?_⟩
  rw [mul_add]
  omega

theorem count_sum (T : ℝ) (X Y : Finset ℝ) :
    count T (X + Y) ≤ #(grid T X + grid T Y) * 2 := by
  have h := (card_le_card (grid_add T X Y)).trans card_add_le
  simpa [count] using h

theorem sum_count (T : ℝ) (X Y : Finset ℝ) :
    #(grid T X + grid T Y) ≤ count T (X + Y) * 2 := by
  have h := (card_le_card (add_grid T X Y)).trans card_sub_le
  simpa [count] using h

theorem triangle (T : ℝ) (X Y Z : Finset ℝ) :
    count T (X + Z) * count T Y ≤
      8 * count T (X + Y) * count T (Y + Z) := by
  calc
    _ ≤ #(grid T X + grid T Z) * 2 * count T Y :=
      Nat.mul_le_mul_right _ (count_sum T X Z)
    _ = 2 * (#(grid T X + grid T Z) * #(grid T Y)) := by unfold count; ring
    _ ≤ 2 * (#(grid T X + grid T Y) * #(grid T Y + grid T Z)) :=
      Nat.mul_le_mul_left _ (ruzsa_triangle_inequality_add_add_add _ _ _)
    _ ≤ 2 * (count T (X + Y) * 2 * (count T (Y + Z) * 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (sum_count _ _ _) (sum_count _ _ _))
    _ = _ := by ring

theorem shift_cover (T : ℝ) (X B : Finset ℝ) :
    count T (X + B) ≤ 2 * count T X * B.card := by
  calc
    _ ≤ #(grid T X + grid T B) * 2 := count_sum _ _ _
    _ ≤ (count T X * B.card) * 2 :=
      Nat.mul_le_mul_right _ (card_add_le.trans (Nat.mul_le_mul_left _ card_image_le))
    _ = _ := by ring

theorem face_cross {A B C S : Finset ℝ} (T : ℝ) (h : B + B ⊆ B + S) :
    count T (A + B + C) * count T B ≤
    16 * S.card * count T (A + B) * count T (B + C) := by
  have inc : A + B + B ⊆ A + B + S := by
    rw [add_assoc, add_assoc]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    exact mem_add.mpr ⟨y, hy, z, h hz, rfl⟩
  have g := (count_mono T inc).trans (shift_cover _ _ _)
  calc
    _ ≤ 8 * count T (A + B + B) * count T (B + C) := triangle _ _ _ _
    _ ≤ 8 * (2 * count T (A + B) * S.card) * count T (B + C) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g)
    _ = _ := by ring

end LinearSums
