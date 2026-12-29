import NearbyEigen

/-! The normalized basis and its inverse depend continuously on
the first matrix at the reference data. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

def columns (v : Fin 3 → Point) : End :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun x => ∑ i, x i • v i
       map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
       map_smul' := by intro c x; simp [Finset.smul_sum,smul_smul] } : Point →ₗ[ℝ] Point)

theorem columns_apply (v : Fin 3 → Point) (x : Point) :
    columns v x = ∑ i, x i • v i := rfl

theorem columns_cont : Continuous columns := by
  apply continuous_clm_apply.mpr
  intro x
  simp only [columns_apply]
  fun_prop

def basis (A : End) := columns (fun i => vector i A)

theorem basis_cont : ContinuousAt basis centerA :=
  columns_cont.continuousAt.comp (continuousAt_pi.mpr (fun i => vector_cont i))

theorem basis_center : basis centerA = ContinuousLinearMap.id ℝ Point := by
  ext x j
  simp only [basis,columns_apply,vector_center,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,axis]
  simp

theorem diagonalized :
    ∀ᶠ A in 𝓝 centerA, ∀ x : Point, A (basis A x) = basis A (diagonal (roots A) x) := by
  filter_upwards [eventually_all.mpr eigenvectors] with A eigen
  intro x
  rw [basis,columns_apply,columns_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,eigen,smul_smul,diagonal_apply,mul_comm]

theorem inverse_cont {A : End} (h : A.IsInvertible) :
    ContinuousAt ContinuousLinearMap.inverse A :=
  (h.contDiffAt_map_inverse (n := ∞)).continuousAt

theorem invertible_near {A : End} (h : A.IsInvertible) :
    ∀ᶠ B in 𝓝 A, B.IsInvertible := by
  have ne : A.inverse ≠ 0 := by
    intro e
    have b := h.self_apply_inverse ex
    rw [e,ContinuousLinearMap.zero_apply,map_zero] at b
    have c := congrFun b 0
    norm_num [ex] at c
  have t : ∀ᶠ B in 𝓝 A, B.inverse ≠ 0 :=
    (inverse_cont h).eventually (isOpen_ne.mem_nhds ne)
  filter_upwards [t] with B hB
  exact of_not_not (fun e => hB (ContinuousLinearMap.inverse_of_not_isInvertible e))

abbrev unitMap := ContinuousLinearMap.id ℝ Point

theorem basis_regular : (basis centerA).IsInvertible := by
  rw [basis_center]
  exact ⟨ContinuousLinearEquiv.refl ℝ Point,rfl⟩

theorem fixed_point_regular : (unitMap-centerA).IsInvertible := by
  have inj : Function.Injective (unitMap-centerA) := by
    intro x y e
    have a : x - y = centerA (x-y) := by
      change x - centerA x = y - centerA y at e
      rw [map_sub]
      convert congrArg (fun u => u-y+centerA x) e using 1 <;> dsimp only <;> abel
    have b := centerA.le_of_opNorm_le (matrices_norm false) (x-y)
    rw [← a] at b
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [b]))
  have onto := LinearMap.surjective_of_injective (f := (unitMap-centerA).toLinearMap) inj
  exact ⟨ContinuousLinearEquiv.ofBijective (unitMap-centerA) (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr onto),rfl⟩

end Critical.Cantor.Near
end
