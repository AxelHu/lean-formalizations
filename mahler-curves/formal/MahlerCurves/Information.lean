import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite Shannon information in nats. Logs at zero are always multiplied
by zero mass. Arbitrary finite sample spaces, no finiteness restriction
on the codomains of the observations. -/

noncomputable section
namespace MahlerCurves
open Real Finset
open scoped Classical
variable {Ω α β γ : Type*} [Fintype Ω]

structure Law (p : Ω → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def cell (s : Finset Ω) (Y : Ω → α) (y : α) := s.filter fun i => Y i = y

omit [Fintype Ω] in
@[simp] theorem in_cell {s : Finset Ω} {Y : Ω → α} {y : α} {i : Ω} :
    i ∈ cell s Y y ↔ i ∈ s ∧ Y i = y := mem_filter

omit [Fintype Ω] in
theorem group_sum (s : Finset Ω) (Y : Ω → α) (f : Ω → ℝ) :
    ∑ y ∈ s.image Y, ∑ i ∈ cell s Y y, f i = ∑ i ∈ s, f i :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem Y hi) f

def mass (p : Ω → ℝ) (Y : Ω → α) (y : α) :=
  ∑ i ∈ cell univ Y y, p i

def entropy (p : Ω → ℝ) (Y : Ω → α) :=
  ∑ i, p i * (-log (mass p Y (Y i)))

def KL (p q : Ω → ℝ) := ∑ i, p i * (log (p i) - log (q i))

def join (C : Ω → α) (Y : Ω → β) (i : Ω) := (C i,Y i)

variable {p q : Ω → ℝ}

theorem Law.le_mass (hp : Law p) (Y : Ω → α) (i : Ω) : p i ≤ mass p Y (Y i) :=
  single_le_sum (f := p) (fun j _ => hp.nn j) (in_cell.mpr ⟨mem_univ i,rfl⟩)

theorem Law.mass_le (hp : Law p) (Y : Ω → α) (y : α) : mass p Y y ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp.nn i)).trans_eq hp.total

theorem Law.entropy_nonneg (hp : Law p) (Y : Ω → α) : 0 ≤ entropy p Y := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (hp.nn i) (neg_nonneg.mpr (log_nonpos
    ((hp.nn i).trans (hp.le_mass Y i)) (hp.mass_le Y _)))

theorem Law.entropy_mono (hp : Law p) {Y : Ω → α} {Z : Ω → β}
    (h : ∀ i j, Z i = Z j → Y i = Y j) : entropy p Y ≤ entropy p Z := by
  apply sum_le_sum
  intro i _
  rcases (hp.nn i).eq_or_lt with he|hi
  · rw [← he,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ hi.le
  apply neg_le_neg
  apply log_le_log (hi.trans_le (hp.le_mass Z i))
  exact sum_le_sum_of_subset_of_nonneg (fun j hj =>
    in_cell.mpr ⟨mem_univ j,h j i (in_cell.mp hj).2⟩) (fun j _ _ => hp.nn j)

theorem log_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x → 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rcases hx.eq_or_lt with rfl|hx'
  · simpa using hy
  rw [← log_div (h hx').ne' hx'.ne']
  have he := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (h hx') hx')) hx
  simpa only [mul_sub,mul_div_cancel₀ _ hx'.ne',mul_one] using he

theorem Law.change (hp : Law p) (hq : Law q) (hac : ∀ i, 0 < p i → 0 < q i)
    (f : Ω → ℝ) (hf : ∀ i, 0 < f i) {b : ℝ} (hb : ∑ i, q i * f i ≤ exp b) :
    ∑ i, p i * log (f i) ≤ KL p q + b := by
  have hs : ∑ i, q i * f i / exp b ≤ 1 := by
    rw [show ∑ i, q i * f i / exp b = (∑ i, q i * f i) / exp b by
          simp only [div_eq_mul_inv,sum_mul],div_le_iff₀ (exp_pos _),one_mul]
    exact hb
  have hi : ∀ i, p i * log (f i) - p i * (log (p i) - log (q i)) - p i * b ≤
      q i * f i / exp b - p i := by
    intro i
    rcases (hp.nn i).eq_or_lt with he|hi
    · rw [← he,zero_mul,zero_mul,zero_mul,sub_zero,sub_zero,sub_zero]
      exact div_nonneg (mul_nonneg (hq.nn i) (hf i).le) (exp_pos _).le
    have hj := hac i hi
    have hh := div_pos (mul_pos hj (hf i)) (exp_pos b)
    have hl := log_cost hi.le hh.le (fun _ => hh)
    rw [log_div (mul_pos hj (hf i)).ne' (exp_pos _).ne',log_mul hj.ne' (hf i).ne',
      log_exp] at hl
    linarith
  have hh := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,hp.total,one_mul,sum_sub_distrib,
    hp.total] at hh
  unfold KL
  linarith

end MahlerCurves
