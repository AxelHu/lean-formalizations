import TiedSingularity

/-! Both chart types in the selected-prefix argument. We retain an
arbitrary set of off-block positions: using a set avoids paying twice
when a pair crosses more than one cut. -/
noncomputable section
open MeasureTheory Set Matrix
namespace Critical.Selected

variable {E : Type*} [MetricSpace E] {I : Type}

/-- The parametrization need not be injective. The uniform local
Lipschitz estimate is required only on the unscaled box. -/
def decoder (g : (I → ℝ) → E) (K L : ℝ) :=
  ∀ u v, (∀ i, ‖u i‖ ≤ K) → (∀ i, ‖v i‖ ≤ K) →
    ∀ t, (∀ i, ‖u i - v i‖ ≤ t) → dist (g u) (g v) ≤ L*t

theorem coordinate_image {X : Set E} {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    {g : (I → ℝ) → E} {K L : ℝ} (hg : decoder g K L)
    (inside : ∀ y ∈ X, ∃ z : I → ℝ, (∀ i, ‖z i‖ ≤ K) ∧
      g (fun i => Real.exp (-a i)*z i) = y) :
    scaledChart X K L a := by
  choose z small eq using fun y : X => inside y y.property
  let u (y : X) (i : I) := Real.exp (-a i)*z y i
  have bound (y : X) (i : I) : ‖u y i‖ ≤ K*Real.exp (-a i) := by
    rw [mul_comm]
    unfold u
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (small y i) (Real.exp_pos _).le
  have unscaled (y : X) (i : I) : ‖u y i‖ ≤ K :=
    (bound y i).trans (mul_le_of_le_one_right ((norm_nonneg _).trans (small y i))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha i))))
  refine ⟨u,bound,fun x y t h => ?_⟩
  rw [← eq x,← eq y]
  exact hg (u x) (u y) (unscaled x) (unscaled y) t h

/-- Diagonal affine image in a singular frame. -/
theorem affine_chart {X : Set E} {a : I → ℝ} (contract : ∀ i, a i ≤ 0)
    {g : (I → ℝ) → E} {K L : ℝ} (hg : decoder g K L)
    (inside : ∀ y ∈ X, ∃ z : I → ℝ, (∀ i, ‖z i‖ ≤ K) ∧
      g (fun i => Real.exp (a i)*z i) = y) :
    scaledChart X K L (fun i => -a i) := by
  refine coordinate_image (fun i => neg_nonneg.mpr (contract i)) hg ?_
  simpa only [neg_neg] using inside

variable {n : Type} [Fintype n] [DecidableEq n] (S : Finset (n × n))

def chartMatrix (z : S → ℝ) : Matrix n n ℝ := Matrix.of fun i j =>
  if h : (i,j) ∈ S then z ⟨(i,j),h⟩ else if i = j then 1 else 0

def rootCost (a : n → ℝ) (i : S) := a i.val.2 - a i.val.1

theorem diagonal_chart (a : n → ℝ) (z : S → ℝ) :
    diagonal (fun i => Real.exp (a i)) * chartMatrix S z =
      chartMatrix S (fun i => Real.exp (-rootCost S a i) * z i) *
        diagonal (fun i => Real.exp (a i)) := by
  ext i j
  rw [diagonal_mul,mul_diagonal]
  simp only [chartMatrix,Matrix.of_apply]
  by_cases h : (i,j) ∈ S
  · simp only [dif_pos h,rootCost,neg_sub,Real.exp_sub]
    field_simp
  · simp only [dif_neg h]
    split_ifs with ne
    · subst j; simp
    · simp

/-- The subspace of a chosen collection of columns. -/
def plane (C : Set n) (A : Matrix n n ℝ) : Submodule ℝ (n → ℝ) :=
  Submodule.span ℝ ((fun j i => A i j) '' C)

theorem plane_scale (C : Set n) (A : Matrix n n ℝ) (a : n → ℝ) :
    plane C (A * diagonal (fun i => Real.exp (a i))) = plane C A := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have eq : (fun i => (A * diagonal (fun i => Real.exp (a i))) i j) =
        Real.exp (a j) • (fun i => A i j) := by
      ext i
      simp only [mul_diagonal,Pi.smul_apply,smul_eq_mul,mul_comm]
    dsimp only
    rw [eq]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨j,hj,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have eq : (fun i => A i j) = (Real.exp (a j))⁻¹ •
        (fun i => (A * diagonal (fun i => Real.exp (a i))) i j) := by
      ext i
      simp only [mul_diagonal,Pi.smul_apply,smul_eq_mul]
      field_simp
    dsimp only
    rw [eq]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨j,hj,rfl⟩

/-- Transfer all chosen planes simultaneously. B is the output frame. -/
theorem flag_chart {J : Type*} (C : J → Set n) (B : Matrix n n ℝ)
    (readout : (J → Submodule ℝ (n → ℝ)) → E) {K L : ℝ} {a : n → ℝ}
    (ordered : ∀ i : S, a i.val.1 ≤ a i.val.2)
    (lip : decoder (fun z => readout (fun j => plane (C j) (B * chartMatrix S z))) K L)
    {X : Set E} (inside : ∀ y ∈ X, ∃ z : S → ℝ, (∀ i, ‖z i‖ ≤ K) ∧
      readout (fun j => plane (C j)
        (B * diagonal (fun i => Real.exp (a i)) * chartMatrix S z)) = y) :
    scaledChart X K L (rootCost S a) := by
  refine coordinate_image (fun i => sub_nonneg.mpr (ordered i)) lip ?_
  intro y hy
  obtain ⟨z,hz,eq⟩ := inside y hy
  refine ⟨z,hz,?_⟩
  refine Eq.trans ?_ eq
  apply congrArg readout
  funext j
  rw [Matrix.mul_assoc,diagonal_chart,← Matrix.mul_assoc,plane_scale]
  rfl

end Critical.Selected
