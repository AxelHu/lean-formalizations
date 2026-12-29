import JetBounds

/-! The test words u 0^n 1 and their transported first directions.
For the argument below the two test vectors need only have no zero
coordinate. There is no condition on higher monomial rates. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre

def headPoint := word [true] 0
def transported := partLin [true] ex
def trial (w : Path) (n : ℕ) := w ++ (List.replicate n false ++ [true])

theorem head_ne (i : Fin 3) : headPoint i ≠ 0 := by
  fin_cases i <;> norm_num [headPoint,word,branch,right,drift]

theorem transported_ne (i : Fin 3) : transported i ≠ 0 := by
  fin_cases i <;> norm_num [transported,partLin_apply,word,branch,ex,right,drift]

theorem shrink_origin (n : ℕ) : shrink n 0 = 0 := by
  ext i
  fin_cases i <;> simp [shrink]

theorem trial_point (w : Path) (n : ℕ) :
    word (trial w n) 0 = word w (shrink n headPoint) := by
  rw [trial,Quad.append,Quad.append,zeros]
  rfl

theorem trial_linear (w : Path) (n : ℕ) :
    partLin (trial w n) ex = partLin w (shrink n transported) := by
  rw [trial,linear_append,linear_append,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,partLin_apply (List.replicate n false),
    zeros,shrink_origin,sub_zero]
  rfl

theorem small_diag (n : ℕ) (x : Point) : ‖shrink n x‖ ≤ (3/5:ℝ)^n*‖x‖ := by
  have a (i : Fin 3) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
  have aux {b : ℝ} (p : 0 ≤ b) (l : b ≤ 3/5) (i : Fin 3) :
      |b^n*x i| ≤ (3/5:ℝ)^n * ‖x‖ := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg p n)]
    exact mul_le_mul (pow_le_pow_left₀ p l n) (a _) (abs_nonneg _) (by positivity)
  exact coord3 _ _ (by positivity) (aux (by norm_num) le_rfl 0)
    (aux (b := 1/2) (by norm_num) (by norm_num) 1)
    (aux (b := 45/101) (by norm_num) (by norm_num) 2)

theorem shifted (w : Path) (x : Point) (n : ℕ) :
    ‖word w (shrink n x) - word w 0‖ ≤ (3/5:ℝ)^n * ‖x‖ := by
  rw [← partLin_apply]
  exact ((partLin w).le_of_opNorm_le (word_unit w) _).trans
    ((one_mul _).le.trans (small_diag n x))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem decay_test {z : Point} (hz : ∀ i, z i ≠ 0) (w : Path)
    (D : Point →L[ℝ] F) (C : ℝ)
    (h : ∀ n : ℕ, ‖D (partLin w (shrink n z))‖ ≤ C * ((3/5:ℝ)^2)^n) : D = 0 := by
  have vanish : D.comp (partLin w) = 0 :=
    linear_test hz (a := 3/5) (b := 1/2) (c := 45/101)
      (d := (3/5)^2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (C := C) h
  ext x
  obtain ⟨u,rfl⟩ := lin_onto w x
  exact DFunLike.congr_fun vanish u

theorem first_vanish {L : ℝ} (pl : 0 ≤ L) (D : Point → Point →L[ℝ] F)
    (lip : ∀ x ∈ Q, ∀ y ∈ Q, ‖D x - D y‖ ≤ L * ‖x-y‖)
    (h : ∀ w, D (word w 0) (partLin w ex) = 0)
    (w : Path) : D (word w 0) = 0 := by
  apply decay_test transported_ne w _ (L*‖headPoint‖*‖transported‖)
  intro n
  have e := h (trial w n)
  rw [trial_linear] at e
  have b := lip _ (word_Q w zero_Q) _ (word_Q (trial w n) zero_Q)
  have dist0 : ‖word w 0 - word (trial w n) 0‖ ≤ (3/5:ℝ)^n * ‖headPoint‖ := by
    rw [norm_sub_rev,trial_point w n]
    exact shifted w headPoint n
  have c := b.trans (mul_le_mul_of_nonneg_left dist0 pl)
  have d : ‖partLin w (shrink n transported)‖ ≤ (3/5:ℝ)^n * ‖transported‖ :=
    by simpa only [partLin_apply] using shifted w transported n
  have upper := ((D (word w 0)-D (word (trial w n) 0)).le_opNorm
    (partLin w (shrink n transported))).trans
    (mul_le_mul c d (norm_nonneg _) (by positivity))
  rw [ContinuousLinearMap.sub_apply,e,sub_zero] at upper
  exact upper.trans_eq (by rw [← pow_mul,mul_comm 2,pow_mul]; ring)

end Critical.Cantor.Jets
end
