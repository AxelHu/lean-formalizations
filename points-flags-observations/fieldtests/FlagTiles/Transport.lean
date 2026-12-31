import FlagTiles.Diagonals

/-! # Exact triangular transport and a predictable matrix estimate -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Transport

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}

lemma written (h : Join X K U s) : X = K * turn s U := by
  apply mul_right_cancel (b := axes s)
  rw [mul_assoc,turn,mul_assoc,inv_mul_cancel,mul_one]
  apply Units.ext
  change X.val * (axes s).val = K.val * ((axes s).val * U.val)
  rw [axes_val h.nz,← Matrix.mul_assoc]
  exact h.product

def back (K : Frame d) (s : Block d) (X : Frame d) := scale s (K⁻¹ * X)

lemma read_back (h : Join X K U s) : back K s X = U := by
  rw [back,written h,inv_mul_cancel_left,scale_turn]

lemma back_m {Ω : Type*} [MeasurableSpace Ω] {F G : Ω → Frame d} {D : Ω → Block d}
    (hf : BorelFrame F) (hd : ∀ i, Measurable fun x ↦ D x i) (hg : BorelFrame G) :
    BorelFrame fun x ↦ back (F x) (D x) (G x) :=
  scale_m hd (times_m hf.inverse hg)

/-- The known left factor cancels even if the chart at the candidate
is far from the origin. -/
lemma cancel (K X Y : Frame d) (s : Block d) :
    (back K s X)⁻¹ * back K s Y = scale s (X⁻¹ * Y) := by
  rw [back,back,scale_relative]
  simp [mul_assoc]

theorem relative (hx : Join X K U s) (hy : Join Y K V s) :
    U⁻¹ * V = scale s (X⁻¹ * Y) := by
  rw [← read_back hx,← read_back hy,cancel]

theorem continued (hx : Join X K U s) (hy : Join Y K V s) :
    X⁻¹ * Y = turn s (U⁻¹ * V) := by
  rw [relative hx hy,turn_scale]

theorem normalized (hx : Join X K U s) (Y : Frame d) (t : Block d) :
    U⁻¹ * back K s Y = scale s (turn t ((scale t X)⁻¹ * scale t Y)) := by
  rw [← read_back hx,cancel,scale_relative,turn_scale]

theorem same_cell (hx : Join X K U s) (he : mesh t X = mesh t Y) :
    U⁻¹ * back K s Y = scale s (turn t ((part t X)⁻¹ * part t Y)) := by
  have e : (part t X)⁻¹ * part t Y = (scale t X)⁻¹ * scale t Y := by
    unfold mesh at he
    simp [part,rest,he,mul_assoc]
  rw [e]
  exact normalized hx Y t

end Transport

section Prediction

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}

def picture (X : Frame d) : Fin d → Block d := fun i j ↦ X.val i j

def estimate (K : Frame d) (s t : Block d) (q : Label d) :=
  picture (back K s (anchor t q))

lemma difference (hu : Bound U C) (hc : 0 ≤ C)
    (h : Near (U⁻¹ * V) H) (hh : 0 ≤ H) :
    dist (picture U) (picture V) ≤ d*(C*H) := by
  have he : V.val - U.val = U.val * ((U⁻¹ * V).val - 1) := by
    rw [Matrix.mul_sub,← Units.val_mul,mul_inv_cancel_left,Matrix.mul_one]
  refine (dist_pi_le_iff (by positivity : 0 ≤ (d:ℝ)*(C*H))).mpr fun i ↦
    (dist_pi_le_iff (by positivity : 0 ≤ (d:ℝ)*(C*H))).mpr fun j ↦ ?_
  rw [dist_comm,Real.dist_eq]
  change |(V.val - U.val) i j| ≤ _
  rw [he,Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ ↦ C*H)
    (fun k _ ↦ ?_)).trans_eq (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))
  rw [Matrix.sub_apply,abs_mul]
  exact mul_le_mul (hu i k) (h k j) (abs_nonneg _) hc

theorem predict (hx : Join X K U s) (hX : CutRecovery.Lower X)
    (h : Gap t s H) (hh : 0 ≤ H) (hu : Bound U C) (hc : 0 ≤ C) :
    dist (picture U) (estimate K s t (mesh t X)) ≤ d*(C*(H*size d)) := by
  have hf := scale_lower t hX
  have he : (scale t X)⁻¹ * scale t (anchor t (mesh t X)) = (part t X)⁻¹ := by
    rw [anchor,mesh,scale_turn,part,rest,mul_inv_rev,inv_inv]
  refine difference hu hc ?_ (mul_nonneg hh (zero_le_one.trans (size_ge d)))
  rw [normalized hx _ t,he]
  exact squeeze h (lower_inv (rest_lower hf)) (inverse_bound (rest_lower hf)
    (fractional hf)) hh (zero_le_one.trans (size_ge d))

end Prediction

end FlagTiles
end
