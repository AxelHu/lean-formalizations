import FlagTrials.Rates

/-! # Counting bounded physical representatives at the sum of root rates -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise

section Boxes

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

open Finset
variable {e : Block d} {B : Set Ω}

def weight (e : Block d) (i j : Fin d) := max 0 (e i - e j)
def capacity (e : Block d) := ∑ i, ∑ j, weight e i j

lemma weight_nn (e : Block d) (i j : Fin d) : 0 ≤ weight e i j :=
  le_max_left _ _

lemma capacity_nn (e : Block d) : 0 ≤ capacity e :=
  sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ weight_nn e i j

def toll (d : ℕ) (b : ℝ) := (d:ℝ)^2 * log (2*b+3)

def boxes (e : Block d) (b : ℝ) (n : ℕ) :=
  Fintype.piFinset fun i ↦ Fintype.piFinset fun j ↦
    let r := ⌈b*exp (weight e i j*n)⌉₊
    Icc (-(r:ℤ)) r

lemma entry_count (hc : 0 ≤ c) (hb : 0 ≤ b) :
    ((Finset.Icc (-(⌈b*exp c⌉₊:ℤ)) (⌈b*exp c⌉₊:ℤ)).card:ℝ) ≤ exp (log (2*b+3) + c) := by
  have he (m : ℕ) : ((m:ℤ)+1- -m).toNat = 2*m+1 := by omega
  rw [Int.card_Icc,he,exp_add,exp_log (by positivity)]
  push_cast
  linarith only [Nat.ceil_lt_add_one (mul_nonneg hb (exp_pos c).le),Real.one_le_exp hc]

theorem boxes_count (e : Block d) (hb : 0 ≤ b) (n : ℕ) :
    ((boxes e b n).card:ℝ) ≤ exp (toll d b + capacity e*n) := by
  have he : toll d b + capacity e*n =
      ∑ i, ∑ j, (log (2*b+3) + weight e i j*n) := by
    simp only [toll,capacity,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,sum_mul]
    ring
  rw [he]
  simp only [boxes,Fintype.card_piFinset,Nat.cast_prod,Real.exp_sum]
  apply prod_le_prod (fun _ _ ↦ by positivity)
  intro i _
  apply prod_le_prod (fun _ _ ↦ by positivity)
  intro j _
  exact entry_count (mul_nonneg (weight_nn e i j) (Nat.cast_nonneg _)) hb

def rangeAt (e : Block d) (b : ℝ) (n : ℕ) :=
  (boxes e b n).image (Function.invFun (FlagTiles.offset (1 : FlagTiles.Label d)))

lemma range_count (e : Block d) (hb : 0 ≤ b) (n : ℕ) :
    ((rangeAt e b n).card:ℝ) ≤ exp (toll d b + capacity e*n) :=
  le_trans (Nat.cast_le.mpr card_image_le) (boxes_count e hb n)

theorem range_mem {p : FlagTiles.Label d}
    (h : ∀ i j, |p.frame.val i j| ≤ b * exp (weight e i j*n)) :
    p ∈ rangeAt e b n := by
  refine mem_image.mpr ⟨offset 1 p,?_,Function.leftInverse_invFun (offset_injective _) _⟩
  refine Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mpr fun j ↦
    mem_Icc.mpr (abs_le.mp ?_)
  apply (Int.cast_le (R := ℝ)).mp
  rw [Int.cast_abs,offset,show (1 : FlagTiles.Label d).frame = 1 from rfl,inv_one,
    one_mul,p.integral.whole.exact,Int.cast_natCast]
  exact (h i j).trans (Nat.le_ceil _)

end Boxes

section Extent

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {e : Block d}

lemma axis_formula (e : Block d) (n : ℕ) (i j : Fin d) :
    |root (nominal e n) i j| = exp (-(e i - e j)*n) :=
  (exp_log (abs_pos.mpr (root_ne _ _ _))).symm.trans
    (congrArg exp (nominal_log e n i j))

lemma contracted (hx : CutRecovery.Lower X) (hb : FlagTiles.Bound X b)
    (he : Monotone e) (n : ℕ) : FlagTiles.Bound (turn (nominal e n) X) b := by
  intro i j
  rw [turn_entry,abs_mul]
  rcases le_or_gt j i with h|h
  · rw [axis_formula]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sub_nonneg.mpr (he h))) (Nat.cast_nonneg _)))).trans (hb i j)
  rw [hx.left i j h,abs_zero,mul_zero]
  exact (abs_nonneg _).trans (hb i j)

def overhead (d : ℕ) (c : ℝ) := (d:ℝ)*(c*FlagTiles.size d)

lemma overhead_nn (d : ℕ) (hc : 0 ≤ c) : 0 ≤ overhead d c :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc (zero_le_one.trans (size_ge d)))

lemma physical_bound (hx : CutRecovery.Lower X) (hb : FlagTiles.Bound X b)
    (h : 0 ≤ b) (he : Monotone e) (n : ℕ) :
    FlagTiles.Bound (anchor (nominal e n) (FlagTiles.mesh (nominal e n) X)) (overhead d b) := by
  have hz := scale_lower (nominal e n) hx
  rw [← ChartMove.original]
  exact hb.mul (contracted (lower_inv (rest_lower hz))
    (inverse_bound (rest_lower hz) (fractional hz)) he n) h

lemma narrow {p : FlagTiles.Label d}
    (hb : FlagTiles.Bound (anchor (nominal e n) p) b) (h : 0 ≤ b) :
    p ∈ rangeAt e b n := by
  apply range_mem
  intro i j
  have hi := hb i j
  unfold FlagTiles.anchor at hi
  rw [turn_entry,abs_mul,axis_formula,neg_mul,exp_neg,← div_eq_inv_mul] at hi
  exact ((div_le_iff₀ (exp_pos _)).mp hi).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))) h)

omit [MeasurableSpace Ω] [MeasurableSpace Y] in
theorem count_tiles {B : Set Ω} (h : 0 ≤ b) (he : Monotone e)
    (hl : ∀ x ∈ B, CutRecovery.Lower (F x)) (hf : ∀ x ∈ B, FlagTiles.Bound (F x) b)
    (v : Ω → Y) (n : ℕ) :
    MeshCounts.One B v (report F (nominal e n)) (toll d (overhead d b) + capacity e*n) :=
  fun _ ↦ ⟨_,range_count e (overhead_nn d h) n,
    fun x hx _ ↦ narrow (physical_bound (hl x hx) (hf x hx) h he n) (overhead_nn d h)⟩

end Extent

end FlagTrials
end
