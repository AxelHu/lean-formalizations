import MahlerCurves.Decoder
import MahlerCurves.Blocks

/-! The entropy recovered from an extra observation can be bounded
below after revealing further information. -/

noncomputable section
namespace WordComponents
open Real Finset MahlerCurves
open scoped Classical
variable {Ω α β γ : Type*} [Fintype Ω] {p : Ω → ℝ}

theorem on_fibre (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β)
    (h : ∀ i j, Y i = Y j → X i = X j) (x : α) :
    ∑ y ∈ (cell univ X x).image Y, mass p Y y = mass p X x := by
  conv_rhs => unfold mass; rw [← group_sum (cell univ X x) Y]
  apply sum_congr rfl
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  apply sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [in_cell,mem_univ,true_and]
  exact ⟨fun e => ⟨(h j i e).trans (in_cell.mp hi).2,e⟩,fun he => he.2⟩

theorem monotone_reveal (hp : Law p) (hfull : ∀ i, 0 < p i) (X : Ω → α) (R : Ω → β) (Z : Ω → γ)
    (hr : ∀ i j, R i = R j → X i = X j)
    (hz : ∀ i j, Z i = Z j → X i = X j) :
    entropy p (join R Z) - entropy p R ≤ entropy p Z - entropy p X := by
  let g := fun z => if 0 < mass p Z z then mass p Z z else 1
  have hg (z : γ) : 0 < g z := by
    unfold g
    split <;> first | assumption | exact zero_lt_one
  have hden (i : Ω) (hi : 0 < p i) : g (Z i) = mass p Z (Z i) := by
    exact if_pos (hi.trans_le (hp.le_mass Z i))
  · refine (hp.decoder R Z hg).trans ?_
    rw [entropy,entropy,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have ha : (cell univ R (R i)).image Z ⊆ (cell univ X (X i)).image Z := by
      apply image_mono
      exact fun j hj => in_cell.mpr ⟨mem_univ _,hr j i (in_cell.mp hj).2⟩
    have hwt : weight R Z g (R i) ≤ mass p X (X i) := by
      rw [← on_fibre p X Z hz (X i)]
      refine (sum_le_sum_of_subset_of_nonneg (f := g) ha (fun z _ _ => (hg z).le)).trans_eq ?_
      apply sum_congr rfl
      intro z h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact hden j (hfull j)
    have hd := (hfull i).trans_le (hp.le_mass Z i)
    have hn := weight_pos R Z hg (mem_image_of_mem R (mem_univ i))
    rw [← mul_sub,price,hden i (hfull i),log_div hn.ne' hd.ne']
    apply mul_le_mul_of_nonneg_left _ (hp.nn i)
    linarith [log_le_log hn hwt]

end WordComponents
