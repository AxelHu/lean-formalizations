import PolynomialClosure

/-! ### PhaseProjector -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! An exact certificate for the one row of the inverse we need. -/

def E : M := Matrix.single 0 0 1

def intRow : Mat ℤ := !![15000206, -450, -505; 0,0,0; 0,0,0]

theorem row_check : intRow * integer true =
    ((15000281:ℤ)*606000606) • (Matrix.single 0 0 1 : Mat ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem int_nonzero (i j : Fin 3) : (integer true * intRow) i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> decide

def row := ((15000281:ℝ)⁻¹) • cast ℝ intRow

theorem unscale_row : row * letter true = E := by
  have hz : cast ℝ (intRow * integer true) = ((15000281:ℝ)*606000606) • E := by
    rw [row_check]
    ext i j
    rw [cast_entry, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, E,
        Matrix.single_apply, Matrix.single_apply]
    split <;> norm_num
  rw [map_mul, scaled, Matrix.mul_smul] at hz
  rw [row, Matrix.smul_mul]
  have eq := congrArg (fun m : M => ((606000606:ℝ)*15000281)⁻¹ • m) hz
  dsimp only at eq
  rw [smul_smul, smul_smul, show ((606000606:ℝ)*15000281)⁻¹*606000606 = 15000281⁻¹ by
    norm_num, show ((606000606:ℝ)*15000281)⁻¹*(15000281*606000606) = 1 by norm_num,
    one_smul] at eq
  exact eq

def projector := letter true * row

theorem projector_nonzero (i j : Fin 3) : projector i j ≠ 0 := by
  have h : cast ℝ (integer true * intRow) i j ≠ 0 := by
    rw [cast_entry]
    exact_mod_cast int_nonzero i j
  rw [map_mul, scaled, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h
  rw [projector, row, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  exact mul_ne_zero (by norm_num) (right_ne_zero_of_mul h)

theorem projector_id {s : ℝ} (h : IsUnit (s • letter true).det) :
    (s • letter true) * E * (s • letter true)⁻¹ = projector := by
  have he : projector * (s • letter true) = (s • letter true) * E := by
    rw [projector, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, unscale_row]
  rw [← he, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.mul_one]

end PlaneWord
end

/-! ### PhaseStretch -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! Diagonal conjugation, with the powers of the small parameter
kept in the numerator. -/

def weightAt (i j : Fin 3) (t : ℝ) (k : Fin 3) :=
  if i = k then 1 else if j = k then t^2 else t

def stretch (i j : Fin 3) (t : ℝ) := Matrix.diagonal (fun k => weightAt i j t k / t)

variable {i j : Fin 3} {t : ℝ}

theorem stretch_one (h : i ≠ j) (ht : t ≠ 0) : (stretch i j t).det = 1 := by
  rw [stretch, Matrix.det_diagonal, Fin.prod_univ_three]
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | norm_num [weightAt, Fin.ext_iff, ht]; field_simp

theorem stretch_cancel (h : i ≠ j) (ht : t ≠ 0) :
    stretch i j t * stretch j i t = 1 := by
  rw [stretch, stretch, Matrix.diagonal_mul_diagonal]
  ext k l
  by_cases hk : k = l
  · subst l
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    unfold weightAt
    split_ifs <;> grind
  simp [hk]

theorem stretch_eval (i j : Fin 3) (P : M) (t : ℝ) (k l : Fin 3) :
    (stretch i j t * P * stretch j i t) k l =
      (weightAt i j t k / t) * P k l * (weightAt j i t l / t) := by
  rw [stretch, stretch, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem weight_cont (i j k : Fin 3) : Continuous fun t => weightAt i j t k := by
  unfold weightAt
  split_ifs <;> fun_prop

theorem weight_zero (i j k : Fin 3) : weightAt i j 0 k = if i = k then 1 else 0 := by
  unfold weightAt
  split_ifs <;> norm_num

end PlaneWord
end

/-! ### PhaseCurve -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! A curve of conjugates whose limit is a prescribed transvection.
The input P will be a conjugate of the first coordinate projector. -/

open Filter Topology

def axis (a t : ℝ) := 1 + a * t^2

def quotient (a t : ℝ) := 3*a + 3*a^2*t^2 + a^3*t^4

theorem remove_discontinuity (a t : ℝ) : axis a t ^ 3 - 1 = quotient a t * t^2 := by
  unfold axis quotient
  ring

def numerator (i j : Fin 3) (a : ℝ) (P : M) (t : ℝ) : M :=
  1 + quotient a t • (Matrix.diagonal (weightAt i j t) * P *
    Matrix.diagonal (weightAt j i t))

def curve (i j : Fin 3) (a : ℝ) (P : M) (t : ℝ) : M :=
  (axis a t)⁻¹ • numerator i j a P t

theorem axis_cont (a : ℝ) : Continuous (axis a) := by
  unfold axis
  fun_prop

theorem curve_cont (i j : Fin 3) (a : ℝ) (P : M) :
    ContinuousAt (curve i j a P) 0 := by
  have hg : Continuous (numerator i j a P) := by
    apply continuous_matrix
    intro k l
    simp only [numerator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul, quotient]
    have h := weight_cont i j k
    have g := weight_cont j i l
    fun_prop
  exact ((axis_cont a).continuousAt.inv₀ (by simp [axis] : axis a 0 ≠ 0)).smul
    hg.continuousAt

theorem curve_zero (i j : Fin 3) (a : ℝ) (P : M) :
    curve i j a P 0 = Matrix.transvection i j (3*a*P i j) := by
  have hm : axis a 0 = 1 := by simp [axis]
  rw [curve, hm, inv_one, one_smul]
  unfold numerator Matrix.transvection
  congr 1
  ext k l
  rw [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, weight_zero,
    weight_zero, Matrix.single_apply, smul_eq_mul]
  by_cases hi : i = k
  · subst k
    by_cases hj : j = l
    · subst l
      simp [quotient]
    simp [hj]
  simp [hi]

theorem curve_value {i j : Fin 3} (h : i ≠ j) (a : ℝ) (P : M)
    {t : ℝ} (ht : t ≠ 0) :
    curve i j a P t = stretch i j t *
      ((axis a t)⁻¹ • (1 + (axis a t ^ 3 - 1) • P)) * stretch j i t := by
  rw [curve, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, stretch_cancel h ht, Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg (fun x : M => (axis a t)⁻¹ • x)
  apply congrArg (fun x : M => 1 + x)
  ext k l
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    stretch_eval, smul_eq_mul, smul_eq_mul, remove_discontinuity]
  field_simp

end PlaneWord
end

/-! ### PhaseElementary -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! A diagonal torus and one matrix with a sufficiently spread
conjugate of the first coordinate projector generate the full special
linear group in polynomial closure. -/

open Filter Topology

def diagCurve (z : ℝ) (k : Fin 3) := if k = 0 then z^2 else z⁻¹

theorem diag_one {z : ℝ} (hz : z ≠ 0) :
    (Matrix.diagonal (diagCurve z)).det = 1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num [diagCurve, Fin.ext_iff]
  field_simp

theorem diag_value {z : ℝ} (hz : z ≠ 0) :
    Matrix.diagonal (diagCurve z) = z⁻¹ • (1 + (z^3 - 1) • E) := by
  ext i j
  rw [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, E, Matrix.single_apply, smul_eq_mul, smul_eq_mul]
  by_cases he : i = j
  · subst j
    by_cases h : i = 0
    · simp [h, diagCurve]
      field_simp
    simp [diagCurve, h, Ne.symm h]
  simp only [he, if_false]
  rw [if_neg (by grind : ¬(0 = i ∧ 0 = j))]
  ring

variable {S : Set M} {B : M}

def TorusIn (S : Set M) :=
  ∀ u : Fin 3 → ℝ, (Matrix.diagonal u).det = (1:ℝ) → Hull S (Matrix.diagonal u)

def Stable (S : Set M) := ∀ {x y}, x ∈ S → y ∈ S → x*y ∈ S

theorem conjugate (hs : Stable S) (hd : TorusIn S) (h : IsUnit B.det)
    (h₁ : Hull S B) (h₂ : Hull S B⁻¹) {z : ℝ} (hz : z ≠ 0) :
    Hull S (z⁻¹ • (1 + (z^3 - 1) • (B * E * B⁻¹))) := by
  have e := (h₁.mul hs (hd _ (diag_one hz))).mul hs h₂
  rw [diag_value hz, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_nonsing_inv _ h] at e
  exact e

theorem elementary (hs : Stable S) (hd : TorusIn S) (h : IsUnit B.det)
    (h₁ : Hull S B) (h₂ : Hull S B⁻¹) {i j : Fin 3} (hij : i ≠ j)
    (ha : (B * E * B⁻¹) i j ≠ 0) (c : ℝ) : Hull S (Matrix.transvection i j c) := by
  let P := B * E * B⁻¹
  let a := c / (3 * P i j)
  have hh : 3*a*P i j = c := by
    dsimp only [a]
    have he : P i j ≠ 0 := ha
    field_simp
  have ht := (curve_cont i j a P).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [curve_zero, hh] at ht
  apply (Hull.closed S).mem_of_tendsto ht
  have hn := (axis_cont a).continuousAt.eventually_ne
    (by simp [axis] : axis a 0 ≠ 0)
  filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with t ht hz
  have ht' : t ≠ 0 := ht
  rw [curve_value hij a P ht']
  exact ((hd _ (stretch_one hij ht')).mul hs
    (conjugate hs hd h h₁ h₂ hz)).mul hs (hd _ (stretch_one hij.symm ht'))

theorem full (hs : Stable S) (hd : TorusIn S) (h : IsUnit B.det)
    (h₁ : Hull S B) (h₂ : Hull S B⁻¹) (ha : ∀ i j, (B * E * B⁻¹) i j ≠ 0)
    (X : M) (hx : X.det = 1) : Hull S X := by
  apply Matrix.diagonal_transvection_induction (Hull S)
  · exact fun u hu => hd _ (hu.trans hx)
  · rintro ⟨i,j,hij,c⟩
    exact elementary hs hd h h₁ h₂ hij (ha i j) c
  exact fun _ _ hx hy => hx.mul hs hy

end PlaneWord
end
