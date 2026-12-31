import MahlerCurves.Information

/-! A decoder using only the list of candidates per cell. Extra records
can be kept throughout via the coarse observation C. -/

noncomputable section
namespace MahlerCurves
open Real Finset
open scoped Classical
variable {Ω α β γ : Type*} [Fintype Ω]

variable {p : Ω → ℝ} {g : β → ℝ}

def weight (C : Ω → α) (Y : Ω → β) (g : β → ℝ) (c : α) :=
  ∑ y ∈ (cell univ C c).image Y, g y

def price (C : Ω → α) (Y : Ω → β) (g : β → ℝ) (i : Ω) :=
  weight C Y g (C i) / g (Y i)

theorem weight_pos (C : Ω → α) (Y : Ω → β) (hg : ∀ y, 0 < g y)
    {c : α} (hc : c ∈ univ.image C) : 0 < weight C Y g c := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  exact sum_pos (fun y _ => hg y)
    ⟨Y i,mem_image_of_mem Y (in_cell.mpr ⟨hi,rfl⟩)⟩

theorem price_pos (C : Ω → α) (Y : Ω → β) (hg : ∀ y, 0 < g y)
    (i : Ω) : 0 < price C Y g i :=
  div_pos (weight_pos C Y hg (mem_image_of_mem C (mem_univ i))) (hg _)

theorem mass_join (p : Ω → ℝ) (C : Ω → α) (Y : Ω → β) (c : α) (y : β) :
    mass p (join C Y) (c,y) = ∑ i ∈ cell (cell univ C c) Y y, p i := by
  unfold mass
  congr 1
  ext i
  simp [join]

theorem Law.per_cell (hp : Law p) (C : Ω → α) (Y : Ω → β) (hg : ∀ y, 0 < g y)
    (c : α) (hc : c ∈ univ.image C) :
    ∑ i ∈ cell univ C c, p i * (log (mass p C (C i)) -
      log (mass p (join C Y) (join C Y i)) - log (price C Y g i)) ≤ 0 := by
  let s := cell univ C c
  let w := weight C Y g c
  let x := mass p C c
  have hw : 0 < w := weight_pos C Y hg hc
  have hx : 0 ≤ x := sum_nonneg (fun i _ => hp.nn i)
  let a := fun y => mass p (join C Y) (c,y)
  have hxy (y : β) : a y ≤ x := by
    unfold a x
    rw [mass_join]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hp.nn i)
  have hcost (y : β) :
      a y * (log x - log (a y) - log (w / g y)) ≤ x / w * g y - a y := by
    have hy : 0 ≤ a y := sum_nonneg (fun i _ => hp.nn i)
    rcases hy.eq_or_lt with he|he
    · rw [← he,zero_mul,sub_zero]
      exact mul_nonneg (div_nonneg hx hw.le) (hg _).le
    have h₁ := he.trans_le (hxy y)
    have h₂ := mul_pos (div_pos h₁ hw) (hg y)
    have h := log_cost hy h₂.le (fun _ => h₂)
    rw [log_mul (div_pos h₁ hw).ne' (hg _).ne',log_div h₁.ne' hw.ne'] at h
    rw [log_div hw.ne' (hg _).ne']
    linarith
  have ht : ∑ y ∈ s.image Y, a y = x := by
    simp only [a,mass_join]
    exact group_sum s Y p
  rw [← group_sum (cell univ C c) Y]
  calc
    _ ≤ ∑ y ∈ s.image Y, (x / w * g y - a y) := by
      apply sum_le_sum
      intro y _
      refine le_trans ?_ (hcost y)
      conv_rhs => lhs; unfold a; rw [mass_join]
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,hiy⟩ := in_cell.mp hi
      have hie := (in_cell.mp hi).2
      unfold price join
      rw [hie,hiy]
      exact le_rfl
    _ = 0 := by
      rw [sum_sub_distrib,← mul_sum,ht]
      exact sub_eq_zero.mpr (div_mul_cancel₀ x hw.ne')

theorem Law.decoder (hp : Law p) (C : Ω → α) (Y : Ω → β) (hg : ∀ y, 0 < g y) :
    entropy p (join C Y) - entropy p C ≤ ∑ i, p i * log (price C Y g i) := by
  have hh := sum_nonpos (hp.per_cell C Y hg)
  rw [group_sum] at hh
  simp only [mul_sub,sum_sub_distrib] at hh
  simp only [entropy,mul_neg,sum_neg_distrib]
  linarith

end MahlerCurves
