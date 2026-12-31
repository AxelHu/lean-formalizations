import CutRecovery.Point
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # One determinant for a transverse strip -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery

section Smoothing

open Module
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Y : Ω → E} {S : Set Ω}
    {r R : ℝ} {α : ℝ≥0∞}

/-- The small-ball hypothesis is on the original law restricted to S.
No finite cover or particular positions of a grid are needed. -/
lemma spread (m : Measure E) [m.IsAddHaarMeasure] (hS : MeasurableSet S)
    (hy : Measurable Y) (hr : 0 < r)
    (h : ∀ z, μ {x ∈ S | Y x ∈ ball z r} ≤ α)
    {P : Set E} (hP : MeasurableSet P) (hc : ∀ x ∈ S, ball (Y x) r ⊆ P) :
    m (ball 0 r) * μ S ≤ α * m P := by
  letI : ProperSpace E := FiniteDimensional.proper_real E
  let D := {p : Ω × E | p.1 ∈ S ∧ dist (Y p.1) p.2 < r}
  have hd : MeasurableSet D := (measurable_fst hS).inter
    (measurableSet_lt ((hy.comp measurable_fst).dist measurable_snd) measurable_const)
  have h1 : (μ.prod m) D = m (ball 0 r) * μ S := by
    rw [Measure.prod_apply hd,← lintegral_indicator_const hS]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S
    · have he : Prod.mk x ⁻¹' D = ball (Y x) r := by
        ext z
        simp only [D,mem_preimage,mem_setOf_eq,hx,true_and,mem_ball,dist_comm]
      rw [he,indicator_of_mem hx,m.addHaar_ball_of_pos (Y x) hr,m.addHaar_ball_of_pos 0 hr]
    simp [D,hx,Set.preimage,Set.indicator]
  rw [← h1,Measure.prod_apply_symm hd,← lintegral_indicator_const hP]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ P
  · rw [indicator_of_mem hz]
    exact h z
  rw [indicator_of_notMem hz]
  have he : (fun x ↦ (x,z)) ⁻¹' D = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hz (hc x hx.1 (mem_ball.mpr (by rw [dist_comm]; exact hx.2)))
  dsimp only
  rw [he,measure_empty]

end Smoothing

section Volume

open Module
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Y : Ω → E} {S : Set Ω}
    {r R : ℝ} {α : ℝ≥0∞}

/-- If the image has diameter R, add an input ball whose image fits in
a ball of the same radius. The determinant controls this test even for
a highly eccentric image. -/
theorem squeeze (A : E →ₗ[ℝ] E) (ha : LinearMap.det A ≠ 0)
    (hS : MeasurableSet S) (hy : Measurable Y) (hr : 0 < r) (hR : 0 < R)
    (h : ∀ z, μ {x ∈ S | Y x ∈ ball z r} ≤ α)
    (hsmall : ∀ x, ‖x‖ < r → ‖A x‖ < R)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ‖A (Y x - Y y)‖ ≤ R) :
    μ S ≤ α * ENNReal.ofReal (|(LinearMap.det A)⁻¹| * (2 * R / r) ^ finrank ℝ E) := by
  letI := FiniteDimensional.proper_real E
  rcases S.eq_empty_or_nonempty with h0|⟨x0,h0⟩
  · rw [h0,measure_empty]
    exact zero_le _
  let m : Measure E := Measure.addHaar
  let B := ball (A (Y x0)) (2 * R)
  have hb : MeasurableSet (A ⁻¹' B) :=
    A.continuous_of_finiteDimensional.measurable measurableSet_ball
  have ht : ∀ x ∈ S, ball (Y x) r ⊆ A ⁻¹' B := by
    intro x hx z hz
    rw [mem_preimage]
    change dist (A z) (A (Y x0)) < 2 * R
    rw [two_mul]
    apply (dist_triangle _ (A (Y x)) _).trans_lt
    rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
    exact add_lt_add_of_lt_of_le (hsmall _ (by rwa [← dist_eq_norm])) (hd _ hx _ h0)
  apply (ENNReal.mul_le_mul_iff_right (measure_ball_pos m (0:E) hr).ne'
    measure_ball_lt_top.ne).mp
  apply (spread m hS hy hr h hb ht).trans_eq
  have hprice : |(LinearMap.det A)⁻¹| * (2 * R) ^ finrank ℝ E =
      |(LinearMap.det A)⁻¹| * (2 * R / r) ^ finrank ℝ E * r ^ finrank ℝ E := by
    rw [mul_assoc,← mul_pow,div_mul_cancel₀ _ hr.ne']
  unfold B
  rw [m.addHaar_preimage_linearMap ha,m.addHaar_ball_of_pos _ (by positivity : 0 < 2 * R),
    m.addHaar_ball_of_pos _ hr,← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul (abs_nonneg _),hprice,ENNReal.ofReal_mul (by positivity)]
  ac_rfl

end Volume

section ChangedRow

open Module Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {d y : I → ℝ} {j : I} {u R : ℝ}

/-- Rescale one scalar test to the scale of its ambient cube. -/
def tilt (A : Matrix I I ℝ) (j : I) (d : I → ℝ) (u : ℝ) :=
  A.updateRow j ((u • d) ᵥ* A)

theorem determinant : LinearMap.det (toLin' (tilt A j d u)) = u * d j * A.det := by
  rw [LinearMap.det_toLin',tilt]
  have he : (u • d) ᵥ* A = ∑ i, (u • d) i • A i := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vecMul,dotProduct]
  rw [he,det_updateRow_sum,Pi.smul_apply,smul_eq_mul,smul_eq_mul]

theorem edge : (tilt A j d u *ᵥ y) j = u * (d ⬝ᵥ (A *ᵥ y)) := by
  rw [tilt,mulVec,updateRow_self,← dotProduct_mulVec,smul_dotProduct,smul_eq_mul]

theorem unchanged {i : I} (h : i ≠ j) : (tilt A j d u *ᵥ y) i = (A *ᵥ y) i := by
  rw [tilt,mulVec,updateRow_ne h]
  rfl

theorem two_bounds (j : I) (hR : 0 ≤ R)
    (h : ‖A *ᵥ y‖ ≤ R) (hz : |u * (d ⬝ᵥ (A *ᵥ y))| ≤ R) :
    ‖toLin' (tilt A j d u) y‖ ≤ R := by
  rw [toLin'_apply,pi_norm_le_iff_of_nonneg hR]
  intro i
  by_cases he : i = j
  · rw [he,edge,Real.norm_eq_abs]
    exact hz
  rw [unchanged he]
  exact (norm_le_pi_norm _ _).trans h

theorem two_strict (j : I) (hR : 0 < R)
    (h : ‖A *ᵥ y‖ < R) (hz : |u * (d ⬝ᵥ (A *ᵥ y))| < R) :
    ‖toLin' (tilt A j d u) y‖ < R := by
  rw [toLin'_apply,pi_norm_lt_iff hR]
  intro i
  by_cases he : i = j
  · rw [he,edge,Real.norm_eq_abs]
    exact hz
  rw [unchanged he]
  exact (norm_le_pi_norm _ _).trans_lt h

end ChangedRow

section Band

open Module Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {d y : I → ℝ} {j : I} {u R : ℝ}

section Residual
omit [DecidableEq I]
variable {c b : ℝ} {f : I → ℝ} {x : I → ℝ}

def near (ε : ℝ) (f : I → ℝ) (c : ℝ) (x : I → ℝ) (v : ℝ) : Prop :=
  |v - (c + f ⬝ᵥ x)| ≤ ε

lemma tight {ε z : ℝ} (h : near ε d b x z) (h' : near ε f c x z) :
    |(d - f) ⬝ᵥ x - (c - b)| ≤ 2 * ε := by
  have ht := (abs_sub _ _).trans (add_le_add (show |z - (c + f ⬝ᵥ x)| ≤ ε from h') h)
  rw [sub_dotProduct,two_mul]
  convert ht using 2
  ring

lemma thickness {ε z z' : ℝ} (h : near ε d b x z) (h' : near ε f c x z)
    (k : near ε d b y z') (k' : near ε f c y z') :
    |(d - f) ⬝ᵥ (x - y)| ≤ 4 * ε := by
  have a := tight h h'
  have b' := tight k k'
  rw [dotProduct_sub]
  have H := (abs_sub _ _).trans (add_le_add a b')
  rw [sub_sub_sub_cancel_right] at H
  exact H.trans_eq (by ring)
end Residual

section Gain
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set Ω} {Y X : Ω → I → ℝ} {Z : Ω → ℝ} {f : I → ℝ}
    {b c ε r : ℝ} {α : ℝ≥0∞}

/-- One determinant replaces the count of small cells intersecting
a thin slice. Only the tested coefficient j must separate the two slopes. -/
theorem band (hy : Measurable Y) (hS : MeasurableSet S) (ha : A.det ≠ 0)
    (hu : 0 < u) (hR : 0 < R) (hr : 0 < r) (he : u * (4 * ε) ≤ R)
    (hj : d j ≠ f j)
    (hs : ∀ x, ‖x‖ < r → ‖A *ᵥ x‖ < R ∧ |u * ((d-f) ⬝ᵥ (A *ᵥ x))| < R)
    (hm : ∀ z, μ {x ∈ S | Y x ∈ ball z r} ≤ α)
    (h1 : ∀ x ∈ S, near ε d b (X x) (Z x))
    (h2 : ∀ x ∈ S, near ε f c (X x) (Z x))
    (hx : ∀ x ∈ S, ∀ y ∈ S,
      X x - X y = A *ᵥ (Y x - Y y) ∧ ‖X x - X y‖ ≤ R) :
    μ S ≤ α * ENNReal.ofReal (|(u * (d j - f j) * A.det)⁻¹| *
      (2 * R / r) ^ Fintype.card I) := by
  have hn : LinearMap.det (toLin' (tilt A j (d-f) u)) ≠ 0 := by
    rw [determinant,Pi.sub_apply]
    exact mul_ne_zero (mul_ne_zero hu.ne' (sub_ne_zero.mpr hj)) ha
  have hv : ∀ x ∈ S, ∀ y ∈ S, ‖toLin' (tilt A j (d-f) u) (Y x - Y y)‖ ≤ R := by
    intro x hx' y hy'
    obtain ⟨hxy,hb⟩ := hx _ hx' _ hy'
    apply two_bounds j hR.le
    · rwa [← hxy]
    rw [← hxy,abs_mul,abs_of_pos hu]
    exact (mul_le_mul_of_nonneg_left (thickness (h1 x hx') (h2 x hx')
      (h1 y hy') (h2 y hy')) hu.le).trans he
  have hh := squeeze _ hn hS hy hr hR hm
    (fun x hx ↦ two_strict j hR (hs x hx).1 (hs x hx).2) hv
  rw [determinant,Pi.sub_apply,Module.finrank_pi] at hh
  exact hh
end Gain

end Band

end LocalTest.Masked.FirstCut
end
