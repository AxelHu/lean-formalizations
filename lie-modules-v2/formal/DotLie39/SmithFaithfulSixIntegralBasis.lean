import CommutingLifts.LieVerticesCycloQuotIntegers

namespace DotLie39.SmithFaithfulSix
open Module NumberField CommutingLifts.LieVertices
open scoped Classical
noncomputable section

/-- A two by two integral matrix satisfying the sixth-root quadratic
has trace one. In the diagonal case an integral root would be necessary. -/
theorem quadratic_six_matrix_trace (M:Matrix (Fin 2) (Fin 2) ℤ)
    (h:M^2-M+1=0) : M.trace=1 := by
  have HA := congrArg (fun A:Matrix (Fin 2) (Fin 2) ℤ => A 0 0) h
  have HB := congrArg (fun A:Matrix (Fin 2) (Fin 2) ℤ => A 0 1) h
  have HC := congrArg (fun A:Matrix (Fin 2) (Fin 2) ℤ => A 1 0) h
  simp only [pow_two,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,Matrix.zero_apply,
    Matrix.mul_apply,Fin.sum_univ_two] at HA HB HC
  norm_num at HA HB HC
  rw [Matrix.trace_fin_two]
  by_contra H
  have Hnz : M 0 0 + M 1 1 - 1 ≠ 0 := by omega
  have E1 : M 0 1 * (M 0 0 + M 1 1 - 1) = 0 := by linarith [HB]
  have E2 : M 1 0 * (M 0 0 + M 1 1 - 1) = 0 := by linarith [HC]
  have h01 := (mul_eq_zero.mp E1).resolve_right Hnz
  have h10 := (mul_eq_zero.mp E2).resolve_right Hnz
  rw [h01,h10] at HA
  rcases le_or_gt (M 0 0) 0 with H0 | H0
  · nlinarith [sq_nonneg (M 0 0)]
  · have H1 : 1 ≤ M 0 0 := by omega
    nlinarith [mul_nonneg (show 0≤M 0 0 by omega) (show 0≤M 0 0-1 by omega)]

theorem square_factor_three_unit (a c:ℤ) (h:a*a*c = -3) : IsUnit a := by
  have H := congrArg Int.natAbs h
  simp only [Int.natAbs_mul] at H
  have H' : a.natAbs*a.natAbs*c.natAbs=3 := H
  have Hc : 0<c.natAbs := by
    by_contra Hn
    have H0 : c.natAbs=0 := by omega
    rw [H0,mul_zero] at H'
    contradiction
  have Ha : 0<a.natAbs := by
    by_contra Hn
    have H0:a.natAbs=0 := by omega
    simp [H0] at H'
  have Hd : a.natAbs*a.natAbs ≤ 3 := by
    calc
      _ ≤ a.natAbs*a.natAbs*c.natAbs := Nat.le_mul_of_pos_right _ Hc
      _ = 3 := H'
  have H1 : a.natAbs=1 := by nlinarith
  rw [Int.isUnit_iff]
  omega

/-- The integral trace pairing transforms by the square of the
coordinate determinant. No maximal-order or discriminant theorem is assumed. -/
theorem trace_pairing_det_two {R:Type} [CommRing R]
    (B:Basis (Fin 2) ℤ R) (x y:R) :
    Algebra.trace ℤ R (x*x) * Algebra.trace ℤ R (y*y) -
      Algebra.trace ℤ R (x*y) * Algebra.trace ℤ R (y*x) =
      (B.repr x 0*B.repr y 1-B.repr x 1*B.repr y 0)^2 *
      (Algebra.trace ℤ R (B 0*B 0) * Algebra.trace ℤ R (B 1*B 1) -
      Algebra.trace ℤ R (B 0*B 1) * Algebra.trace ℤ R (B 1*B 0)) := by
  have E (z:R) : B.repr z 0 • B 0 + B.repr z 1 • B 1=z := by
    simpa only [Fin.sum_univ_two] using B.sum_repr z
  have H (u v:R) : Algebra.trace ℤ R (u*v) =
      B.repr u 0 * B.repr v 0 * Algebra.trace ℤ R (B 0*B 0) +
      B.repr u 0 * B.repr v 1 * Algebra.trace ℤ R (B 0*B 1) +
      B.repr u 1 * B.repr v 0 * Algebra.trace ℤ R (B 1*B 0) +
      B.repr u 1 * B.repr v 1 * Algebra.trace ℤ R (B 1*B 1) := by
    rw [←Algebra.traceForm_apply]
    conv_lhs => rw [←E u,←E v]
    simp only [map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply]
    simp only [zsmul_eq_mul,Int.cast_id,Algebra.traceForm_apply]
    ring
  rw [H x x,H y y,H x y,H y x]
  ring

/-- A free rank-two integral algebra containing an actual sixth-root
quadratic generator has the requested basis. -/
theorem quadratic_six_integral_basis {R:Type} [CommRing R]
    (B:Basis (Fin 2) ℤ R) (z:R) (hz:z^2-z+1=0) :
    ∃ C:Basis (Fin 2) ℤ R, C 0=1 ∧ C 1=z := by
  let M := Algebra.leftMulMatrix B z
  have HM : M^2-M+1=0 := by
    unfold M
    rw [←map_pow,←map_sub,←map_one (Algebra.leftMulMatrix B),←map_add,hz,map_zero]
  have HT : Algebra.trace ℤ R z=1 := by
    rw [Algebra.trace_eq_matrix_trace B]
    exact quadratic_six_matrix_trace M HM
  have H1 : Algebra.trace ℤ R 1=2 := by
    rw [Algebra.trace_eq_matrix_trace B,map_one,Matrix.trace_one]
    norm_num
  have HZ : z*z=z-1 := by
    rw [pow_two] at hz
    linear_combination hz
  have H2 : Algebra.trace ℤ R (z*z)=-1 := by
    rw [HZ,map_sub,HT,H1]
    norm_num
  have D := trace_pairing_det_two B 1 z
  simp only [one_mul,mul_one,H1,HT,H2] at D
  let P : Matrix (Fin 2) (Fin 2) ℤ := fun i j => B.repr (![1,z] j) i
  have HD : P.det = B.repr 1 0*B.repr z 1-B.repr 1 1*B.repr z 0 := by
    rw [Matrix.det_fin_two]
    change B.repr 1 0 * B.repr z 1 - B.repr z 0 * B.repr 1 1 = _
    ring
  have HU : IsUnit P.det := by
    apply square_factor_three_unit P.det (Algebra.trace ℤ R (B 0*B 0) *
      Algebra.trace ℤ R (B 1*B 1) - Algebra.trace ℤ R (B 0*B 1) *
      Algebra.trace ℤ R (B 1*B 0))
    rw [HD,←pow_two]
    norm_num at D
    exact D.symm
  let C := B.map (Matrix.toLinearEquiv B P HU)
  have HC (i:Fin 2) : C i = ![1,z] i := by
    change Matrix.toLinearEquiv B P HU (B i)=_
    rw [Matrix.toLinearEquiv_apply,Matrix.toLin_self]
    exact B.sum_repr _
  exact ⟨C,HC 0,HC 1⟩

theorem faithful_six_integer_basis (F:Type) [Field F] [NumberField F]
    [IsCyclotomicExtension {6} ℚ F] :
    ∃ B:Basis (Fin 2) ℤ (𝓞 F), B 0=1 ∧ B 1=CycloQuot.integralZeta 6 F := by
  have Hrank : finrank ℤ (𝓞 F)=2 := by
    rw [CycloQuot.integer_rank 6 F]
    decide
  let B := (Module.finBasis ℤ (𝓞 F)).reindex (finCongr Hrank)
  let z := CycloQuot.integralZeta 6 F
  have H := (CycloQuot.integralZeta_spec 6 F).isRoot_cyclotomic (by decide)
  rw [Polynomial.cyclotomic_six] at H
  have Hz : z^2-z+1=0 := by
    simpa [Polynomial.IsRoot,z] using H
  exact quadratic_six_integral_basis B z Hz

end
end DotLie39.SmithFaithfulSix
