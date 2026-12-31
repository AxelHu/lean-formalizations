import MahlerCurves.Decoder
import Mathlib.Analysis.InnerProductSpace.Basic

/-! A Gaussian decoder. Only one direction of exponential tilting is
needed for each possible displacement. -/

noncomputable section
namespace MahlerCurves
open Real Finset
open scoped RealInnerProductSpace
open scoped Classical
variable {Ω α : Type*} [Fintype Ω]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p q : Ω → ℝ} {C : Ω → α} {Y : Ω → E} {z : E}

/-- Centred linear statistics with variance proxy 1/2. -/
def Laplace (q : Ω → ℝ) (Y : Ω → E) (z : E) :=
  ∀ v : E, ∑ i, q i * exp ⟪z - Y i,v⟫ ≤ exp (‖v‖^2 / 4)

def tilt (z y : E) := exp (-(‖z-y‖^2) / 2)

omit [InnerProductSpace ℝ E] in
theorem tilt_pos (z y : E) : 0 < tilt z y := exp_pos _

theorem tilt_ratio (z y v : E) :
    tilt z (y+v) / tilt z y = exp ⟪z-y,v⟫ * exp (-(‖v‖^2) / 2) := by
  unfold tilt
  rw [← exp_sub,← exp_add,← sub_sub,norm_sub_sq_real]
  congr 1
  ring

def disps (C : Ω → α) (Y : Ω → E) :=
  (univ.filter fun ij : Ω × Ω => C ij.1 = C ij.2).image (fun ij => Y ij.1 - Y ij.2)

omit [InnerProductSpace ℝ E] in
theorem disp_mem {i j : Ω} (h : C j = C i) : Y j - Y i ∈ disps C Y :=
  mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

omit [InnerProductSpace ℝ E] in
theorem in_disps {v : E} (h : v ∈ disps C Y) :
    ∃ i j, C i = C j ∧ Y i - Y j = v := by
  obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp h
  exact ⟨i,j,(mem_filter.mp hij).2,he⟩

theorem price_le (C : Ω → α) (Y : Ω → E) (z : E) (i : Ω) :
    price C Y (tilt z) i ≤
      ∑ v ∈ disps C Y, exp ⟪z-Y i,v⟫ * exp (-(‖v‖^2) / 2) := by
  let s := (cell univ C (C i)).image Y
  have h : s.image (fun y => y - Y i) ⊆ disps C Y := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact disp_mem (in_cell.mp hj).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun v _ _ =>
    mul_nonneg (exp_pos _).le (exp_pos _).le))
  rw [sum_image (fun _ _ _ _ h => sub_left_inj.mp h)]
  simp only [← tilt_ratio,add_sub_cancel]
  exact le_of_eq (by simp [price,weight,s,div_eq_mul_inv,sum_mul])

theorem Laplace.disp_bound (h : Laplace q Y z) (C : Ω → α) (hq : Law q) :
    ∑ i, q i * price C Y (tilt z) i ≤ ∑ v ∈ disps C Y, exp (-(‖v‖^2) / 4) := by
  refine le_trans (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (price_le C Y z i) (hq.nn i)) ?_
  simp only [Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (h v) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem Laplace.comparison (h : Laplace q Y z) (C : Ω → α) (hp : Law p) (hq : Law q)
    (hac : ∀ i, 0 < p i → 0 < q i) {b : ℝ}
    (hb : ∑ v ∈ disps C Y, exp (-(‖v‖^2) / 4) ≤ exp b) :
    entropy p (join C Y) - entropy p C ≤ KL p q + b :=
  (hp.decoder C Y (tilt_pos z)).trans (hp.change hq hac _ (price_pos C Y (tilt_pos z))
    ((h.disp_bound C hq).trans hb))

end MahlerCurves
