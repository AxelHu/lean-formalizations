import MahlerCurves.Comparison

/-! An unconditional common initial interval: the entire partition is
preserved at every n with 2n below the Mahler measure. For a
transcendental parameter this is all lengths. -/

noncomputable section
namespace MahlerCurves
open Real Filter
open scoped Topology Polynomial
variable {n : ℕ} {a t b : ℝ}

variable {s : Region}

theorem initial_collapse {V : Submodule ℤ (Plane n)} (hV : Optimal (kernel n a t) b V)
    (hb : 0 < b) (x : Plane n) (hx : x ∈ kernel n a t) (hc : ‖x‖^2 < b) :
    out V x = 0 := by
  by_contra hn
  have he : 0 < sqVol (out V ∘ fun _ : Unit => x) := by
    change 0 < sqVol (fun _ : Unit => out V x)
    rw [sqVol_one]
    exact pow_pos (norm_pos_iff.mpr hn) 2
  have hd := hV.residual (kernel_integral _ _ _) hb _
    (fun _ : Unit => hx) (independent_of_sqVol he)
  change b ^ Fintype.card Unit ≤ sqVol (fun _ : Unit => out V x) at hd
  rw [sqVol_one,Fintype.card_unit,pow_one] at hd
  exact hc.not_ge (hd.trans (pow_le_pow_left₀ (norm_nonneg _) (out_bound V x) 2))

theorem code_diameter (u v : Word n) : ‖code u - code v‖ ^ 2 ≤ 2*(n:ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin n ⊕ Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      cases i <;> simp only [PiLp.sub_apply,first_code,second_code] <;>
        split_ifs <;> norm_num
    _ = _ := by simp; ring

theorem Lift.initial (h : Lift a t s) (he : ¬BoundedMahler a (2*(n:ℝ))) (u v : Word n) :
    reading s u = reading s v ↔ readAt a t u = readAt a t v := by
  refine ⟨read_of_reading h.through,fun huv => ?_⟩
  obtain ⟨p,hp,hh⟩ := exists_larger he
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  have hb₀ : 0 < b := lt_of_le_of_lt (by positivity) hb
  obtain ⟨V,hV⟩ := (kernel_integral n a t).optimum hb₀
  apply h.refine hp hb₀ hb' hV
  rw [← sub_eq_zero,← map_sub]
  exact initial_collapse hV hb₀ _ (readAt_eq.mp huv) ((code_diameter u v).trans_lt hb)

theorem Lift.initial_entropy (h : Lift a t s) (he : ¬BoundedMahler a (2*(n:ℝ)))
    (q : Word n → ℝ) :
    entropy q (reading s) = entropy q (readAt a t) := by
  simp only [entropy,mass_sum,h.initial he]

theorem exact_transcendental (ha : a ∈ Set.Ioo 0 1) (ht : ¬ IsAlgebraic ℚ a) (t : ℝ) :
    ∃ s, Admissible s ∧ (a,t) ∈ s ∧ ∀ (n : ℕ) (u v : Word n),
      reading s u = reading s v ↔ readAt a t u = readAt a t v := by
  obtain ⟨s,h⟩ := select ha t
  exact ⟨s,h.allowed,h.through,fun _ => h.initial (fun hh => ht hh.1)⟩

end MahlerCurves
