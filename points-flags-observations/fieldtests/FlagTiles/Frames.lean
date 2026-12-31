import FlagTiles.Transport

/-! # An exact two-endpoint change of frame -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Upper

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}
variable {g P Q : Frame d}

theorem change (hx : g * X = U * P) (hy : g * Y = V * Q) :
    U⁻¹ * V = P * (X⁻¹ * Y) * Q⁻¹ := by
  have ha : P = U⁻¹ * (g * X) := by rw [hx,inv_mul_cancel_left]
  have hb : Q = V⁻¹ * (g * Y) := by rw [hy,inv_mul_cancel_left]
  rw [ha,hb]
  simp [mul_assoc]

theorem change_scaled (s : Block d) (hx : g * X = U * P) (hy : g * Y = V * Q) :
    scale s (U⁻¹ * V) = scale s P * scale s (X⁻¹ * Y) * scale s Q⁻¹ := by
  rw [change hx hy,scale_mul,scale_mul]

def Shrinks (s : Block d) := ∀ i j, j < i → |root s i j| ≤ 1

lemma scale_upper (h : Shrinks s) (i j : Fin d) (hij : i ≤ j) (P : Frame d) :
    |(scale s P).val i j| ≤ |P.val i j| := by
  have hr : |root s j i| ≤ 1 := by
    rcases hij.eq_or_lt with h'|h'
    · subst j
      rw [root,mul_inv_cancel₀ (nz _),abs_one]
    exact h _ _ h'
  rw [scale_at,show (unitEntry (s i))⁻¹ * P.val i j * unitEntry (s j) =
    root s j i * P.val i j by unfold root; ring,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hr

theorem upper_bound (h : Shrinks s) (hp : Typical.Upper P.val) (hb : Bound P C) :
    Bound (scale s P) C := by
  intro i j
  apply le_trans _ (hb i j)
  rcases le_or_gt i j with hh|hh
  · exact scale_upper h i j hh P
  rw [scale_at,hp i j hh,mul_zero,zero_mul]

lemma upper_near (h : Shrinks s) (hp : Typical.Upper P.val) (hb : Near P C) :
    Near (scale s P) C := by
  intro i j
  apply le_trans _ (hb i j)
  rcases lt_trichotomy i j with hh|hh|hh
  · rw [Matrix.one_apply_ne hh.ne,sub_zero,sub_zero]
    exact scale_upper h i j hh.le P
  · subst j
    rw [scale_at,mul_assoc,mul_comm (P.val i i),←mul_assoc,inv_mul_cancel₀ (nz _),one_mul]
  · rw [scale_at,hp i j hh,mul_zero,zero_mul]

end Upper

section Overlap

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}
variable {g P Q : Frame d}

structure Cap (P : Frame d) (C : ℝ) : Prop where
  above : Typical.Upper P.val
  inverse : Typical.Upper P.inv
  size : Bound P C
  back : Bound P⁻¹ C

lemma Cap.swap (h : Cap P C) : Cap P⁻¹ C :=
  ⟨h.inverse,h.above,h.back,by rw [inv_inv];exact h.size⟩

structure Overlap (g X U : Frame d) (C : ℝ) : Prop where
  first : CutRecovery.Lower X
  second : CutRecovery.Lower U
  lift : ∃ P : Frame d, g * X = U * P ∧ Cap P C

lemma Overlap.reverse (h : Overlap g X U C) : Overlap g⁻¹ U X C := by
  obtain ⟨P,hp,hs⟩ := h.lift
  refine ⟨h.second,h.first,P⁻¹,?_,hs.swap⟩
  apply mul_right_cancel (b := P)
  rw [mul_assoc,← hp,inv_mul_cancel_left,
    mul_assoc,inv_mul_cancel,mul_one]

def factor (d : ℕ) (C : ℝ) := ((d:ℝ)*C)^2

lemma factor_nn (d : ℕ) (C : ℝ) : 0 ≤ factor d C := sq_nonneg _

theorem overlap (h : Shrinks s) (hx : Overlap g X U C) (hy : Overlap g Y V C)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hb : Bound (scale s (X⁻¹ * Y)) D) :
    Bound (scale s (U⁻¹ * V)) (factor d C * D) := by
  obtain ⟨P,hp,hs⟩ := hx.lift
  obtain ⟨Q,hq,ht⟩ := hy.lift
  rw [change_scaled s hp hq]
  exact (((upper_bound h hs.above hs.size).mul hb hc).mul
    (upper_bound h ht.inverse ht.back) (by positivity)).mono
    (le_of_eq (by unfold factor;ring))

end Overlap

end FlagTiles
end
