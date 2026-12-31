import FlagTiles.Diameter

/-! # Normalizing by signed diagonals and comparing widths -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Conjugate

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}

def scale (s : Block d) (X : Frame d) := (axes s)⁻¹ * X * axes s

def mesh (s : Block d) (X : Frame d) := label (scale s X)

def part (s : Block d) (X : Frame d) := rest (scale s X)

def anchor (s : Block d) (q : Label d) := turn s q.frame

lemma turn_scale (s : Block d) (X : Frame d) : turn s (scale s X) = X := by
  simp [turn,scale,mul_assoc]

lemma scale_turn (s : Block d) (X : Frame d) : scale s (turn s X) = X := by
  simp [turn,scale,mul_assoc]

lemma turn_times (s : Block d) (X Y : Frame d) : turn s (X*Y) = turn s X * turn s Y := by
  simp [turn,mul_assoc]

lemma scale_relative (s : Block d) (X Y : Frame d) :
    (scale s X)⁻¹ * scale s Y = scale s (X⁻¹ * Y) := by
  simp [scale,mul_assoc]

lemma scale_mul (s : Block d) (X Y : Frame d) :
    scale s (X*Y) = scale s X * scale s Y := by
  simp [scale,mul_assoc]

theorem tile (s : Block d) (X : Frame d) :
    X = anchor s (mesh s X) * turn s (part s X) := by
  rw [anchor,mesh,part,← turn_times,decompose,turn_scale]

lemma scale_at (s : Block d) (X : Frame d) (i j : Fin d) :
    (scale s X).val i j = (unitEntry (s i))⁻¹ * X.val i j * unitEntry (s j) := by
  change ((Matrix.diagonal (fun a ↦ (unitEntry (s a))⁻¹) * X.val) *
    Matrix.diagonal (fun a ↦ unitEntry (s a))) i j = _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]

lemma scale_lower (s : Block d) (hx : CutRecovery.Lower X) : CutRecovery.Lower (scale s X) := by
  have he : (scale s X)⁻¹ = scale s X⁻¹ := by simp [scale,mul_assoc]
  refine ⟨fun i j h ↦ ?_,fun i j h ↦ ?_,fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [scale_at,hx.left i j h,mul_zero,zero_mul]
  · change ((scale s X)⁻¹).val i j = 0
    rw [he,scale_at,(lower_inv hx).left i j h,mul_zero,zero_mul]
  · rw [scale_at,hx.unit,mul_one,inv_mul_cancel₀ (nz _)]
  · change ((scale s X)⁻¹).val i i = 1
    rw [he,scale_at,(lower_inv hx).unit,mul_one,inv_mul_cancel₀ (nz _)]

variable {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Frame d} {D : Ω → Block d}

lemma scale_m (hd : ∀ i, Measurable fun x ↦ D x i) (hf : BorelFrame F) :
    BorelFrame fun x ↦ scale (D x) (F x) :=
  times_m (times_m (Nested.axes_m hd).inverse hf) (Nested.axes_m hd)

lemma mesh_m (hd : ∀ i, Measurable fun x ↦ D x i) (hf : BorelFrame F) :
    Measurable fun x ↦ mesh (D x) (F x) :=
  label_m (scale_m hd hf)

end Conjugate

section Ratio

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}

def root (s : Block d) (i j : Fin d) := unitEntry (s i) * (unitEntry (s j))⁻¹

lemma root_ne (s : Block d) (i j : Fin d) : root s i j ≠ 0 :=
  mul_ne_zero (nz _) (inv_ne_zero (nz _))

lemma turn_entry (s : Block d) (X : Frame d) (i j : Fin d) :
    (turn s X).val i j = root s i j * X.val i j := by
  rw [turn_left,root]
  ring

lemma scale_entry (s : Block d) (X : Frame d) (i j : Fin d) :
    root s i j * (scale s X).val i j = X.val i j := by
  rw [← turn_entry,turn_scale]

def Gap (s t : Block d) (L : ℝ) :=
  ∀ i j, j < i → |root s i j| ≤ L * |root t i j|

def Near (X : Frame d) (C : ℝ) :=
  ∀ i j, |X.val i j - (1 : Atlas.Square (Fin d)) i j| ≤ C

lemma near_of_lower (hx : CutRecovery.Lower X) (hc : 0 ≤ C)
    (h : ∀ i j, j < i → |X.val i j| ≤ C) : Near X C := by
  intro i j
  rcases lt_trichotomy i j with hi|hi|hi
  · rw [hx.left i j hi,Matrix.one_apply_ne hi.ne,sub_zero,abs_zero]
    exact hc
  · subst j
    rw [hx.unit,Matrix.one_apply_eq,sub_self,abs_zero]
    exact hc
  · rw [Matrix.one_apply_ne hi.ne',sub_zero]
    exact h _ _ hi

theorem squeeze (h : Gap s t H) (hx : CutRecovery.Lower X) (hb : Bound X C)
    (hh : 0 ≤ H) (hc : 0 ≤ C) : Near (scale t (turn s X)) (H*C) := by
  apply near_of_lower (scale_lower _ (turn_lower _ hx)) (mul_nonneg hh hc)
  intro i j hj
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (root_ne t i j))
  rw [← abs_mul,scale_entry,turn_entry,abs_mul]
  exact (mul_le_mul (h i j hj) (hb i j) (abs_nonneg _) (mul_nonneg hh (abs_nonneg _))).trans_eq
    (by ring)

lemma Near.bound (hx : Near X C) : Bound X (1+C) := by
  intro i j
  have hu : |(1 : Atlas.Square (Fin d)) i j| ≤ 1 := by
    by_cases he : i = j
    · rw [he,Matrix.one_apply_eq,abs_one]
    · rw [Matrix.one_apply_ne he,abs_zero]
      exact zero_le_one
  refine (le_trans (le_of_eq ?_) (abs_add_le _ _)).trans (add_le_add hu (hx i j))
  rw [add_sub_cancel]

end Ratio

end FlagTiles
end
