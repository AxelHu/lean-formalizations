import MahlerCurves.Information

/-! Independent blocks and deterministic reading of their concatenation. -/

noncomputable section
namespace MahlerCurves
open Real Finset
open scoped Classical
variable {Ω α β γ : Type*} [Fintype Ω]

def both (X : Ω → α) (Y : β → γ) (ij : Ω × β) := (X ij.1,Y ij.2)

theorem mass_sum (p : Ω → ℝ) (X : Ω → α) (x : α) :
    mass p X x = ∑ i, if X i = x then p i else 0 := by
  rw [mass,cell,sum_filter]

theorem entropy_pull {Ω' : Type*} [Fintype Ω'] (p : Ω' → ℝ) (X : Ω' → α)
    (e : Ω ≃ Ω') :
    entropy (p ∘ e) (X ∘ e) = entropy p X := by
  apply Fintype.sum_equiv e
  intro i
  simp only [Function.comp_apply,mass_sum]
  rw [e.sum_comp (fun j => if X j = X (e i) then p j else 0)]

theorem mass_both [Fintype β] (p : Ω → ℝ) (q : β → ℝ) (X : Ω → α) (Y : β → γ)
    (x : α) (y : γ) :
    mass (fun z => p z.1*q z.2) (both X Y) (x,y) = mass p X x * mass q Y y := by
  rw [mass_sum,mass_sum,mass_sum,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hx : X i = x <;> by_cases hy : Y j = y <;> simp [both,hx,hy]

theorem both_law [Fintype β] {p : Ω → ℝ} {q : β → ℝ} (hp : Law p) (hq : Law q) :
    Law (fun z : Ω × β => p z.1*q z.2) := by
  refine ⟨fun _ => mul_nonneg (hp.nn _) (hq.nn _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,hq.total,mul_one,hp.total]

theorem entropy_both [Fintype β] {p : Ω → ℝ} {q : β → ℝ} (hp : Law p) (hq : Law q)
    (X : Ω → α) (Y : β → γ) :
    entropy (fun z => p z.1*q z.2) (both X Y) = entropy p X + entropy q Y := by
  rw [entropy,Fintype.sum_prod_type]
  have he (i : Ω) (j : β) : (p i*q j) * -log
      (mass (fun z => p z.1*q z.2) (both X Y) (X i,Y j)) =
        p i*(-log (mass p X (X i))) * q j + p i * (q j * -log (mass q Y (Y j))) := by
    rw [mass_both]
    rcases (hp.nn i).eq_or_lt with h|h
    · simp [← h]
    rcases (hq.nn j).eq_or_lt with h'|h'
    · simp [← h']
    rw [log_mul (h.trans_le (hp.le_mass X i)).ne' (h'.trans_le (hq.le_mass Y j)).ne']
    ring
  trans ∑ i, ∑ j, (p i*(-log (mass p X (X i))) * q j + p i * (q j * -log (mass q Y (Y j))))
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
  · simp only [sum_add_distrib,← mul_sum,hq.total,mul_one,← sum_mul,hp.total,one_mul,entropy]

end MahlerCurves
