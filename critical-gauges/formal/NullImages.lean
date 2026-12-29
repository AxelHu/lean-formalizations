import CarrierLength
import BoundaryTarget
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! One carrier for all Lipschitz images. The distance is the ordinary
Euclidean distance, while Lipschitz bounds on the source use the sup norm. -/

noncomputable section
namespace Critical.Cantor.Walk
open MeasureTheory Real Quad

variable {K : Set Point} {p : ℝ} {g : Point → ℝ} {L : NNReal}

theorem null_image (k : Attractor K) (h : Range p) (lip : LipschitzOnWith L g K) :
    volume (g '' carrier K p) = 0 := by
  have a := (lip.mono (carrier_sub k p)).hausdorffMeasure_image_le
    (by norm_num : (0:ℝ) ≤ 1)
  rw [hausdorffMeasure_real,length_zero k h,mul_zero] at a
  exact bot_unique a

theorem image_measurable (k : Attractor K) (c : Centered p)
    (lip : LipschitzOnWith L g K) : AEMeasurable g (source k c.1) := by
  have incl : ∀ᵐ x ∂source k c.1, x ∈ K := by
    rw [ae_iff]
    exact measure_mono_null (Set.compl_subset_compl.mpr (carrier_sub k p)) (carrier_full k c)
  have a := lip.continuousOn.aemeasurable (μ := source k c.1) k.compact.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem incl] at a

theorem singular_image (k : Attractor K) (c : Centered p)
    (lip : LipschitzOnWith L g K) :
    ((source k c.1).map g).MutuallySingular volume := by
  let E := toMeasurable volume (g '' carrier K p)
  have me : MeasurableSet E := measurableSet_toMeasurable _ _
  refine ⟨Eᶜ,me.compl,?_,?_⟩
  · rw [Measure.map_apply_of_aemeasurable (image_measurable k c lip) me.compl]
    apply measure_mono_null _ (carrier_full k c)
    intro x hx h
    exact hx (subset_toMeasurable volume _ (show g x ∈ g '' carrier K p from ⟨x,h,rfl⟩))
  · rw [compl_compl]
    unfold E
    rw [measure_toMeasurable]
    exact null_image k c.1 lip

theorem smooth_image (k : Attractor K) (c : Centered p)
    (a : ∀ x ∈ K, ContDiffAt ℝ 1 g x) :
    ((source k c.1).map g).MutuallySingular volume := by
  have local_lip : LocallyLipschitzOn K g := by
    intro x hx
    obtain ⟨b,s,hs,r⟩ := (a x hx).exists_lipschitzOnWith
    exact ⟨b,s,mem_nhdsWithin_of_mem_nhds hs,r⟩
  obtain ⟨_,lip⟩ := local_lip.exists_lipschitzOnWith_of_compact k.compact
  exact singular_image k c lip

theorem analytic_image (k : Attractor K) (c : Centered p)
    (a : ∀ x ∈ K, AnalyticAt ℝ g x) :
    ((source k c.1).map g).MutuallySingular volume :=
  smooth_image k c (fun x hx => (a x hx).contDiffAt)

theorem polynomial_lip (k : Attractor K) (a : Rep g) :
    ∃ L : NNReal, LipschitzOnWith L g K := by
  obtain ⟨q,t,rfl⟩ := a
  refine ⟨⟨39*‖q‖,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [Real.dist_eq,add_sub_add_right_eq_sub]
  exact variation k q x hx y hy

theorem radius_coord (z x : Point) (i : Fin 3) : |x i - z i| ≤ distance z x := by
  rw [distance,← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  unfold square
  fin_cases i <;> linarith! only [sq_nonneg (x 0-z 0),sq_nonneg (x 1-z 1),sq_nonneg (x 2-z 2)]

theorem square_coord (z x y : Point) (i : Fin 3) :
    |(x i-z i)^2-(y i-z i)^2| ≤ dist x y * (distance z x+distance z y) := by
  have a := (abs_add_le _ _).trans (add_le_add (radius_coord z x i) (radius_coord z y i))
  rw [show (x i-z i)^2-(y i-z i)^2 = (x i-y i)*(x i-z i+(y i-z i)) by ring,abs_mul]
  exact mul_le_mul (abs_le.mpr (coord x y i)) a (abs_nonneg _) dist_nonneg

theorem distance_lip (z : Point) : LipschitzWith 3 (distance z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have p : 0 ≤ distance z x := sqrt_nonneg _
  have q : 0 ≤ distance z y := sqrt_nonneg _
  rw [Real.dist_eq,NNReal.coe_ofNat]
  rcases lt_or_ge 0 (distance z x+distance z y) with pos|zero
  · apply le_of_mul_le_mul_right _ pos
    rw [← abs_of_pos pos,← abs_mul,mul_comm (distance z x-distance z y),← sq_sub_sq,abs_of_pos pos,
      recover,recover,square,square,abs_le]
    constructor <;> linarith only [abs_le.mp (square_coord z x y 0),
      abs_le.mp (square_coord z x y 1),abs_le.mp (square_coord z x y 2)]
  · have e : distance z x - distance z y = 0 := by linarith
    rw [e,abs_zero]
    positivity

theorem explicit_images (k : Attractor K) (c : Centered p) :
    (∀ g : Point → ℝ, Rep g → ((source k c.1).map g).MutuallySingular volume) ∧
      ∀ z : Point, ((source k c.1).map (distance z)).MutuallySingular volume := by
  constructor
  · intro f a
    obtain ⟨_,lip⟩ := polynomial_lip k a
    exact singular_image k c lip
  · intro z
    exact singular_image k c (distance_lip z).lipschitzOnWith

end Critical.Cantor.Walk
