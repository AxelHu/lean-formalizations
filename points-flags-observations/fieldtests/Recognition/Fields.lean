import Recognition.Grid

/-! # Relative matrix distance and Euclidean affine fields -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Classical BigOperators Topology ENNReal NNReal ProbabilityTheory
namespace Recognition
open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band
universe u

section Coefficients

open LocalTest.Masked.Atlas LocalTest.Masked.Infinity Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} {φ : E ≃L[ℝ] Block d}
    {x y : Atlas.Basis (Fin (d+1))} {r B Δ : ℝ} {F : Paired.Field E}

abbrev Table (d : ℕ) := Fin d × Fin (d+1) → ℝ

def slope (R : Table d) : Square (Fin d) :=
  Matrix.of fun i j ↦ R (i,j.succ)

def fromTable (φ : E ≃L[ℝ] Block d) (R : Table d) : Paired.Field E :=
  (φ.symm (fun i ↦ R (i,0)),φ.symm.toContinuousLinearMap.comp
    ((slope R).mulVecLin.toContinuousLinearMap.comp φ.toContinuousLinearMap))

lemma read_slope (φ : E ≃L[ℝ] Block d) (R : Table d) (x : E) :
    (fromTable φ R).2 x = φ.symm ((slope R) *ᵥ φ x) := rfl

lemma read_first (φ : E ≃L[ℝ] Block d) (R : Table d) :
    (fromTable φ R).1 = φ.symm (fun i ↦ R (i,0)) := rfl

def toField (φ : E ≃L[ℝ] Block d) : Table d →ₗ[ℝ] Paired.Field E where
  toFun := fromTable φ
  map_add' R S := by
    refine Prod.ext ?_ (ContinuousLinearMap.ext fun x ↦ ?_)
    · exact map_add φ.symm (fun i ↦ R (i,0)) (fun i ↦ S (i,0))
    change φ.symm ((slope R + slope S) *ᵥ φ x) = φ.symm (slope R *ᵥ φ x) +
      φ.symm (slope S *ᵥ φ x)
    rw [add_mulVec,map_add]
  map_smul' a R := by
    refine Prod.ext ?_ (ContinuousLinearMap.ext fun x ↦ ?_)
    · exact map_smul φ.symm a (fun i ↦ R (i,0))
    change φ.symm ((a • slope R) *ᵥ φ x) = a • φ.symm (slope R *ᵥ φ x)
    rw [smul_mulVec,map_smul]

theorem faithful (φ : E ≃L[ℝ] Block d) : Function.Injective (toField φ) := by
  intro R S h
  change fromTable φ R = fromTable φ S at h
  have hu : (fun i ↦ R (i,0)) = (fun i ↦ S (i,0)) := φ.symm.injective (congrArg Prod.fst h)
  have he : slope R = slope S := by
    apply Matrix.mulVec_injective
    funext y
    have hk := congrArg (fun F : Paired.Field E ↦ F.2 (φ.symm y)) h
    change (fromTable φ R).2 (φ.symm y) = (fromTable φ S).2 (φ.symm y) at hk
    rw [read_slope,read_slope,φ.apply_symm_apply] at hk
    exact φ.symm.injective hk
  funext ⟨i,j⟩
  cases j using Fin.cases with
  | zero => exact congrFun hu i
  | succ j => exact congrArg (fun A ↦ A i j) he

end Coefficients

section Bounds

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

lemma bounds (f : V →ₗ[ℝ] W) (hf : Function.Injective f) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : V, ‖f x‖ ≤ B*‖x‖ ∧ ‖x‖ ≤ B*‖f x‖ := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let B := max 1 (max ‖f.toContinuousLinearMap‖ ‖g.toContinuousLinearMap‖)
  have hf' : ‖f.toContinuousLinearMap‖ ≤ B := le_trans (le_max_left ..) (le_max_right ..)
  have hg' : ‖g.toContinuousLinearMap‖ ≤ B := le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨B,le_max_left ..,fun x ↦ ⟨?_,?_⟩⟩
  · exact (f.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hf' (norm_nonneg _))
  have he : g (f x) = x := LinearMap.congr_fun hg x
  calc
    ‖x‖ = ‖g (f x)‖ := congrArg norm he.symm
    _ ≤ _ := (g.toContinuousLinearMap.le_opNorm (f x)).trans
      (mul_le_mul_of_nonneg_right hg' (norm_nonneg _))

end Bounds

section Table

open LocalTest.Masked.Atlas LocalTest.Masked.Infinity Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} {φ : E ≃L[ℝ] Block d}
    {x y : Atlas.Basis (Fin (d+1))} {r B Δ : ℝ} {F : Paired.Field E}
    {M : Square (Fin (d+1))} {f : Block d → Block d}

def entries (M : Square (Fin (d+1))) : Table d :=
  fun ij ↦ M ij.1.succ ij.2 - (1 : Square (Fin (d+1))) ij.1.succ ij.2

lemma table_norm (h : ∀ u, M *ᵥ point u = point (f u)) :
    ‖entries M‖ = Atlas.sep M 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (show 0 ≤ Atlas.sep M 1 from dist_nonneg)]
    rintro ⟨i,j⟩
    rw [Real.norm_eq_abs]
    exact entry_le M 1 i.succ j
  apply sep_le (norm_nonneg _)
  intro i j
  cases i using Fin.cases with
  | zero =>
    rw [affine_entries h]
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [Ne.symm (Fin.succ_ne_zero j)]
  | succ i =>
    exact (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (entries M) (i,j))

lemma table_action (φ : E ≃L[ℝ] Block d)
    (h : ∀ u, M *ᵥ point u = point (f u)) (x : E) :
    φ (x + atPoint (toField φ (entries M)) x) = f (φ x) := by
  change φ (x + ((fromTable φ (entries M)).1 + (fromTable φ (entries M)).2 x)) = _
  rw [map_add,map_add,read_first,read_slope,φ.apply_symm_apply,φ.apply_symm_apply]
  funext i
  have hx := congrFun (sub_mulVec M (1 : Square (Fin (d+1))) (point (φ x))) i.succ
  rw [h,one_mulVec,Pi.sub_apply,point_succ,point_succ] at hx
  rw [Pi.add_apply,Pi.add_apply]
  have hk : entries M (i,0) + (slope (entries M) *ᵥ φ x) i = f (φ x) i - φ x i := by
    simpa only [entries,slope,Matrix.of_apply,mulVec,dotProduct,Fin.sum_univ_succ,
      Matrix.sub_apply,point_zero,point_succ,mul_one] using hx
  rw [hk,add_sub_cancel]

end Table

section Quotient

open LocalTest.Masked.Atlas LocalTest.Masked.Infinity Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {φ : E ≃L[ℝ] Block d}
    {x y : Atlas.Basis (Fin (d+1))} {r B Δ : ℝ} {F : Paired.Field E}
variable {G : Type*} [Group G] [MulAction G (Block d)]
    {g : G → Atlas.Basis (Fin (d+1))}

theorem moving_frame (h : ∀ P x, (g P).val *ᵥ point x = point (P • x)) (P R : G) (y : Block d) :
    ((g P)⁻¹ * g R).val *ᵥ point y = point (P⁻¹ • R • y) := by
  have hf : Function.Injective (Matrix.mulVec (g P).val) := by
    intro x y hxy
    have hu := congrArg (fun w ↦ (g P).inv *ᵥ w) hxy
    simpa only [mulVec_mulVec,Units.inv_val,one_mulVec] using hu
  apply hf
  rw [h,smul_inv_smul,mulVec_mulVec,← Units.val_mul,mul_inv_cancel_left,h]

omit [FiniteDimensional ℝ E] in
lemma scale_field (hΔ : 0 < Δ) (F : Paired.Field E) (x : E) :
    Δ • atPoint (Δ⁻¹ • F) x = atPoint F x := by
  change Δ • (Δ⁻¹ • F.1 + Δ⁻¹ • F.2 x) = _
  rw [smul_add,smul_inv_smul₀ hΔ.ne',smul_inv_smul₀ hΔ.ne']
  rfl

lemma table_bounds (φ : E ≃L[ℝ] Block d) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ R : Table d, ‖toField φ R‖ ≤ B*‖R‖ ∧ ‖R‖ ≤ B*‖toField φ R‖ :=
  bounds _ (faithful φ)

end Quotient

section Distort

variable {Δ B H X r f : ℝ}

lemma distort (hb : 1 ≤ B)
    (hu : f ≤ B*r) (hl : r ≤ B*f) (hd : 0 < Δ) (hx : 0 < X) :
    (r ≤ Δ / H → Δ⁻¹*f ≤ B/H) ∧
    (Δ / X ≤ r → 1/(B*X) ≤ Δ⁻¹*f) ∧
    (r ≤ Δ → Δ⁻¹*f ≤ B) := by
  have hb' := zero_lt_one.trans_le hb
  constructor
  · intro h
    rw [inv_mul_le_iff₀ hd]
    apply hu.trans
    apply (mul_le_mul_of_nonneg_left h hb'.le).trans_eq
    ring
  constructor
  · intro h
    rw [← div_eq_inv_mul,div_le_div_iff₀ (by positivity) hd,one_mul]
    calc
      Δ ≤ B*f*X := (div_le_iff₀ hx).mp (h.trans hl)
      _ = _ := by ring
  intro h
  rw [inv_mul_le_iff₀ hd]
  exact hu.trans ((mul_le_mul_of_nonneg_left h hb'.le).trans_eq (mul_comm ..))

end Distort

section Relative

open LocalTest.Masked.Atlas LocalTest.Masked.Infinity Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {φ : E ≃L[ℝ] Block d}
    {x y : Atlas.Basis (Fin (d+1))} {r B Δ : ℝ} {F : Paired.Field E}
variable {G : Type*} [Group G] [MulAction G (Block d)]
    {g : G → Atlas.Basis (Fin (d+1))}
    {X H : ℝ}

def RelativeFields (φ : E ≃L[ℝ] Block d) (g : G → Atlas.Basis (Fin (d+1))) (B : ℝ) :=
  ∀ P R : G, ∀ Δ X H : ℝ, 0 < Δ → 0 < X →
    ∃ F : Paired.Field E,
      (∀ y : E, φ (y + Δ • atPoint F y) = P⁻¹ • R • φ y) ∧
      (rel (g P) (g R) ≤ Δ/H → ‖F‖ ≤ B/H) ∧
      (Δ/X ≤ rel (g P) (g R) → 1/(B*X) ≤ ‖F‖) ∧
      (rel (g P) (g R) ≤ Δ → ‖F‖ ≤ B)

theorem relative_fields (φ : E ≃L[ℝ] Block d)
    (ha : ∀ P x, (g P).val *ᵥ point x = point (P • x)) :
    ∃ B : ℝ, 1 ≤ B ∧ RelativeFields φ g B := by
  obtain ⟨B,hb,hu⟩ := table_bounds φ
  refine ⟨B,hb,?_⟩
  intro P R Δ X H hd hx
  let M := ((g P)⁻¹ * g R).val
  let F := toField φ (entries M)
  have hM : ∀ y, M *ᵥ point y = point (P⁻¹ • R • y) := moving_frame ha P R
  refine ⟨Δ⁻¹ • F,?_,?_⟩
  · intro y
    rw [scale_field hd]
    exact table_action φ hM y
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ Δ⁻¹)]
  have ht := hu (entries M)
  rw [table_norm hM] at ht
  exact distort (H := H) hb ht.1 ht.2 hd hx

end Relative

end Recognition
end
