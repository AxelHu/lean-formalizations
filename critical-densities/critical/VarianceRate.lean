import FineDefect

/-! A variance rate for the critical bias, with an error bound
at every positive depth. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real Filter Topology SquareDefect

variable {p : ℝ}

theorem Centered.var_upper (c : Centered p) (n : ℕ) : totalVar p n ≤ n/3 := by
  apply (c.level_variance n).2.trans
  unfold varHi
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem Centered.variance_defect (c : Centered p) :
    Bound (totalVar p) (2*slip) := by
  refine ⟨by norm_num [slip],?_⟩
  intro n m pn pm
  let r := width (n+m)
  have pos : 0 < r := sqrt_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n+m))
  have e : r^2 = (n:ℝ)+m := by
    rw [← Nat.cast_add]
    exact sq_sqrt (Nat.cast_nonneg _)
  let f := fun u v => centeredScore p (n+m) (u++v)
  let g := fun u v => centeredScore p n u + centeredScore p m v
  have h (u v : Path) : |f u v - g u v| ≤ slip := c.1.fine_center n m u v
  have s (u v : Path) : |g u v - f u v| ≤ slip := by rw [abs_sub_comm]; exact h u v
  have a := compare_pairs (n := n) (m := m) c.1 h pos.le
  have b := compare_pairs (n := n) (m := m) c.1 s pos.le
  dsimp only [f,g] at a b
  rw [joined_variance,split_variance] at a b
  have x := c.var_upper (n+m)
  rw [Nat.cast_add] at x
  have y := c.var_upper n
  have z := c.var_upper m
  rw [abs_le]
  change -(2*slip*r) ≤ _ ∧ _ ≤ 2*slip*r
  unfold slip at a b ⊢
  constructor
  · apply le_of_mul_le_mul_left _ pos
    linarith only [b,e,x,y,z,sq_nonneg r]
  · apply le_of_mul_le_mul_left _ pos
    linarith only [a,e,x,y,z,sq_nonneg r]

def VarianceRate (p v : ℝ) :=
  Tendsto (fun n : ℕ => totalVar p n/n) atTop (𝓝 v)

theorem Centered.rate_estimate (c : Centered p) :
    ∃ v : ℝ, VarianceRate p v ∧
      2950621223/10^10 ≤ v ∧ v ≤ 2950621232/10^10 ∧
      ∀ n : ℕ, 0 < n →
        |totalVar p n/n-v| ≤ 14/300000000/√(n:ℝ) := by
  obtain ⟨v,t,h⟩ := c.variance_defect.limit
  have bound (n : ℕ) (a : 0 < n) : varLo ≤ totalVar p n/n ∧ totalVar p n/n ≤ varHi := by
    have g : 0 < (n:ℝ) := Nat.cast_pos.mpr a
    rw [le_div_iff₀ g,div_le_iff₀ g]
    rw [mul_comm varLo,mul_comm varHi]
    exact c.level_variance n
  have l : varLo ≤ v := ge_of_tendsto t
    ((eventually_gt_atTop 0).mono (fun n g => (bound n g).1))
  have u : v ≤ varHi := le_of_tendsto t
    ((eventually_gt_atTop 0).mono (fun n g => (bound n g).2))
  refine ⟨v,t,l,u,?_⟩
  intro n hn
  have eq : 7*(2*slip) = 14/300000000 := by norm_num [slip]
  rw [← eq]
  exact h n hn

end Critical.Cantor.Walk
