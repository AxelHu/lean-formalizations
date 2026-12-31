import Atlas.Exterior
import Typical.Events
import Typical.Recovery

/-! # One-sided estimates using volume and the inverse columns -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Typical
open Matrix LocalTest.Masked.Atlas

section Cofactor

variable {I : Type*} [Fintype I] [DecidableEq I]
theorem adj_box {A : Square I} {a : ℝ} (ha : 1 ≤ a) (h : Bound A a) :
    Bound A.adjugate ((Fintype.card I).factorial * a^(Fintype.card I)) := by
  intro i j
  rw [adjugate_apply,← det_reindex_self (Fintype.equivFin I)]
  apply det_box
  rw [reindex_apply]
  intro k l
  simp only [submatrix_apply,updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · simpa using ha
    · simpa using (zero_le_one.trans ha)
  · exact h _ _

theorem adj_scale (A : Basis I) :
    A.val.adjugate = A.val.det • (A⁻¹).val := by
  calc
    _ = A.val.adjugate * (A.val * (A⁻¹).val) := by rw [Units.mul_inv,mul_one]
    _ = _ := by rw [← mul_assoc,adjugate_mul,smul_mul_assoc,one_mul]

/-- Bounding columns on one side suffices once the volume cannot
decrease exponentially. No singular vectors enter the inverse estimate. -/
theorem inverse_box {A : Basis I} {b : ℝ}
    (hb : 0 ≤ b) (hf : ((Fintype.card I).factorial : ℝ) ≤ exp b)
    (ha : Bound A.val (exp b)) (hd : exp (-b) ≤ |A.val.det|) :
    Bound (A⁻¹).val (exp ((Fintype.card I+2:ℝ)*b)) := by
  intro i j
  have h := adj_box (one_le_exp_iff.mpr hb) ha i j
  rw [adj_scale,smul_apply,smul_eq_mul,abs_mul] at h
  apply le_of_mul_le_mul_left _ (exp_pos (-b))
  refine (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans (h.trans ?_)
  refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end Cofactor

section Diagonal

variable {I : Type*} [Fintype I] [DecidableEq I]
def stretch (t : I → ℝ) : Basis I :=
  ⟨diagonal (fun i => exp (t i)),diagonal (fun i => exp (-t i)),
    by simp [diagonal_mul_diagonal,← exp_add],
    by simp [diagonal_mul_diagonal,← exp_add]⟩

theorem stretch_det (t : I → ℝ) :
    (stretch t).val.det = exp (∑ i, t i) := by
  simp [stretch,exp_sum]

theorem volume_pos (P : Basis I) : 0 < |P.val.det| :=
  abs_pos.mpr ((isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero

theorem volume_product (P Q : Basis I) :
    |P.val.det| * |(P⁻¹*Q : Basis I).val.det| = |Q.val.det| := by
  rw [← abs_mul,← det_mul,← Units.val_mul,mul_inv_cancel_left]

theorem fit_one {P Z : Basis I} {b : ℝ}
    (hb : 0 ≤ b) (hf : ((Fintype.card I).factorial : ℝ) ≤ exp b)
    (hh : Bound (P⁻¹ * Z : Basis I).val (exp b))
    (hd : |P.val.det| * exp (-b) ≤ |Z.val.det|) :
    Fits (exp ((Fintype.card I+2:ℝ)*b)) Z P := by
  have h' : exp (-b) ≤ |(P⁻¹*Z : Basis I).val.det| := by
    apply le_of_mul_le_mul_left _ (volume_pos P)
    rwa [volume_product]
  have hu := inverse_box hb hf hh h'
  rw [_root_.mul_inv_rev,_root_.inv_inv] at hu
  refine ⟨hu,fun i j => (hh i j).trans (exp_le_exp.mpr ?_)⟩
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) hb]

theorem fit_scaled {P R : Basis I} {b : ℝ} {t : I → ℝ}
    (hb : 0 ≤ b) (hf : ((Fintype.card I).factorial : ℝ) ≤ exp b)
    (hc : ∀ i j, |(P⁻¹ * R : Basis I).val i j| ≤ exp (b - t j))
    (hd : |P.val.det| ≤ |R.val.det| * exp ((∑ i, t i)+b)) :
    Fits (exp ((Fintype.card I+2:ℝ)*b)) (R * stretch t) P := by
  apply fit_one hb hf
  · intro i j
    rw [← mul_assoc,Units.val_mul]
    change |((P⁻¹ * R : Basis I).val * diagonal (fun k => exp (t k))) i j| ≤ _
    rw [mul_diagonal,abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_right (hc i j) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,sub_add_cancel]
  · rw [Units.val_mul,det_mul,stretch_det,abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← exp_add,add_neg_cancel_right]

end Diagonal

section Columns

variable {I : Type*} [Fintype I] [DecidableEq I]
open MeasureTheory
variable {Ω Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : Ω → Y} {X : ℕ → Ω → Basis I} {R : Y → Basis I}
/-- The guesses for all diagonal scales are allowed to be arbitrary
functions of the observation. Only upper bounds on the inverse columns
and on forward volume are needed. -/
def Columns (μ : Measure Ω) (v : Ω → Y) (X : ℕ → Ω → Basis I)
    (R : Y → Basis I) (t : ℕ → Y → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Likely μ (fun n w =>
    (∀ i j, |((X n w)⁻¹ * R (v w) : Basis I).val i j| ≤ exp (n*ε - t n (v w) j)) ∧
    |(X n w).val.det| ≤ |(R (v w)).val.det| * exp ((∑ i, t n (v w) i)+n*ε))

theorem grows {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b ≤ exp (n*a) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (b/a))] with n hn
  exact ((div_le_iff₀ ha).mp hn).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem Columns.tracked {t : ℕ → Y → I → ℝ} (h : Columns μ v X R t) : Tracked μ v X := by
  intro ε σ hε hσ
  let a := ε / (Fintype.card I+2:ℝ)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [h a ha σ hσ,grows ha (Fintype.card I).factorial] with n hn hf
  obtain ⟨U,hU,hu,hx⟩ := hn
  refine ⟨U,fun _ _ => 0,fun y _ => R y * stretch (t n y),hU,hu,?_⟩
  intro w hw
  have hb : 0 ≤ (n:ℝ)*a := by positivity
  refine ⟨by simp [le_of_lt (exp_pos _)],?_⟩
  obtain ⟨hc,hd⟩ := hx w hw
  have he := fit_scaled hb hf hc hd
  rwa [show ((Fintype.card I+2:ℝ)*(n*a)) = n*ε by unfold a; field_simp] at he

end Columns

section Rates

variable {I : Type*} [Fintype I] [DecidableEq I]
open MeasureTheory
variable {Ω Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : Ω → Y} {X : ℕ → Ω → Basis I} {R : Y → Basis I}
variable [IsFiniteMeasure μ]

/-- The usual inverse growth rates along a frame, together with the
sum bound on forward volume, are more than sufficient. No convergence
of singular bases is needed. No information on deviations is required. -/
theorem fixed_rates (r : I → ℝ)
    (hm : ∀ n i j, Measurable fun w => ((X n w)⁻¹ * R (v w) : Basis I).val i j)
    (hX : ∀ n, Measurable fun w => (X n w).val.det)
    (hR : Measurable fun w => (R (v w)).val.det)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ i j, ∀ᵐ w ∂μ, ∀ᶠ n in atTop,
      |((X n w)⁻¹ * R (v w) : Basis I).val i j| ≤ exp (n*(ε - r j)))
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᵐ w ∂μ, ∀ᶠ n in atTop,
      |(X n w).val.det| ≤ exp (n*((∑ i, r i)+ε))) : Tracked μ v X := by
  apply Columns.tracked (R := R) (t := fun n _ i => (n:ℝ)*r i)
  intro ε hε
  apply Likely.both
  · apply Likely.all
    intro i
    apply Likely.all
    intro j
    apply Likely.of_ae
    · intro n
      exact measurableSet_le (continuous_abs.measurable.comp (hm n i j)) measurable_const
    simpa only [mul_sub] using hc ε hε i j
  apply Likely.of_ae
  · intro n
    exact measurableSet_le (continuous_abs.measurable.comp (hX n))
      ((continuous_abs.measurable.comp hR).mul measurable_const)
  filter_upwards [hd (ε/2) (half_pos hε)] with w hw
  have hp := volume_pos (R (v w))
  filter_upwards [hw,grows (half_pos hε) |(R (v w)).val.det|⁻¹] with n hn hu
  refine hn.trans ?_
  rw [← Finset.mul_sum,show ((n:ℝ)*(∑ i, r i)+n*ε) =
    n*(ε/2)+n*((∑ i, r i)+ε/2) by ring,exp_add,← mul_assoc]
  exact le_mul_of_one_le_left (exp_pos _).le (by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hp).mp hu)

end Rates

end LocalTest.Masked.Typical
end
