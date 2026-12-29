import EndpointPrice

/-! Positive costs of negative log singular values. The only surviving
trace relation at full dimension is the vector of all ones. -/
noncomputable section
open Finset Set
namespace Critical.Selected
variable {d : ℕ}

def diagonalMean (a : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ i, z i * a i
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' c x := by simp [mul_sum,mul_assoc]

def axis (i : Fin d) : Fin d → ℝ := Pi.single i 1

theorem axis_price (a : Fin d → ℝ) (i : Fin d) :
    diagonalMean a (axis i) = a i := by
  simp [axis,diagonalMean,Pi.single_apply]

theorem trace_price (a : Fin d → ℝ) :
    diagonalMean a 1 = ∑ i, a i := by simp [diagonalMean]

theorem trace_total : diagonalMean (1 : Fin d → ℝ) 1 = (d : ℝ) := by
  simp [diagonalMean]

theorem point_condition {V : Type*} {q : Fin d} {θ : ℝ} {a : Fin d → ℝ} {h : ℝ}
    (ht : θ ∈ Ioc (0:ℝ) 1) (paid : criticalPrice q θ a = h)
    (L : (Fin d → ℝ) → V) (info : V)
    (small : level q θ < d ∧ (∃ i j, a i ≠ a j) ∨ level q θ = d ∧ L 1 ≠ info) :
    h * diagonalMean (1 : Fin d → ℝ) 1 ≠ level q θ * 1 * diagonalMean a 1 ∨
      ∀ t : ℝ, t * diagonalMean (1 : Fin d → ℝ) 1 = level q θ * 1 → L (t • 1) ≠ info := by
  rw [trace_total,trace_price,mul_one]
  rcases small with ⟨lo,ne⟩|⟨eq,nz⟩
  · left
    apply ne_of_lt
    apply cheaper_than_average q ht lo ne
    rw [← paid]
    exact dual_identity q ht a
  · right
    intro t e
    have dn : 0 < (d : ℝ) := eq ▸ level_pos q ht
    have one : t = 1 := mul_right_cancel₀ dn.ne' (e.trans (by rw [eq,one_mul]))
    rwa [one,one_smul]

end Critical.Selected
