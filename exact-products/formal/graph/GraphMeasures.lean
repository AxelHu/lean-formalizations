import LocalOrders
import Mathlib.Probability.Kernel.CondDistrib

/-! ### GraphDifferentiation -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace DimensionLift

/-! Comparing two ambient measures at points sampled from a common part. -/

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

def mass (μ : Measure X) (x : X) (r : ℝ) : ℝ := μ.real (closedBall x r)

theorem mass_nn (μ : Measure X) (x : X) (r : ℝ) : 0 ≤ mass μ x r :=
  measureReal_nonneg

variable [BorelSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X]

lemma at_denominator (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ᵐ x ∂ν, Controls (mass μ x) (mass ν x) := by
  have hs : ∀ᵐ x ∂ν, x ∈ ν.support := Measure.support_mem_ae
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ ν, μ.rnDeriv_lt_top ν, hs] with x h fin hx
  have h' := (ENNReal.tendsto_toReal fin.ne).comp h
  refine ⟨(μ.rnDeriv ν x).toReal + 1,1,by positivity,by norm_num,?_⟩
  filter_upwards [positive, h'.eventually (gt_mem_nhds
    (show (μ.rnDeriv ν x).toReal < _ + 1 by linarith))] with r hr hu
  have hp := (Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)
  have hpos : 0 < (ν (closedBall x r)).toReal :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  simp only [mass,measureReal_def,one_mul]
  simp only [Function.comp_apply,ENNReal.toReal_div] at hu
  exact (div_lt_iff₀ hpos).mp hu |>.le

theorem common_part {ξ μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (left : ξ ≪ μ) (right : ξ ≪ ν) :
    ∀ᵐ x ∂ξ, EquivalentMass (mass μ x) (mass ν x) := by
  filter_upwards [(at_denominator μ ν).filter_mono right.ae_le,
    (at_denominator ν μ).filter_mono left.ae_le] with x p q
  exact ⟨p,q⟩

theorem on_piece {A : Type*} [MeasurableSpace A]
    {α β : Measure A} [IsFiniteMeasure α] [IsFiniteMeasure β]
    {s : Set A} (hs : MeasurableSet s) (ac : α.restrict s ≪ β)
    {g : A → X} (m : Measurable g) :
    ∀ᵐ a ∂α, a ∈ s → EquivalentMass (mass (α.map g) (g a)) (mass (β.map g) (g a)) := by
  have h : α.restrict s ≪ α :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  apply (ae_restrict_iff' hs).mp
  exact ae_of_ae_map m.aemeasurable (common_part (h.map m) (ac.map m))

end DimensionLift
end

/-! ### GraphBalls -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace DimensionLift

/-!
The reference experiment replaces the conditional graph parameter
by an independent one, with a uniform Lipschitz bound on a given set.
-/

variable {Z X A : Type*} [MetricSpace Z] [MetricSpace X] [MeasurableSpace Z]
    [MeasurableSpace X] [MeasurableSpace A] [BorelSpace X]

def atBase (g : Z × A → X) (z : Z) : A → X := fun a ↦ g (z,a)

omit [MetricSpace Z] [MetricSpace X] [BorelSpace X] in
lemma atBase_m {g : Z × A → X} (m : Measurable g) (z : Z) : Measurable (atBase g z) :=
  m.comp (measurable_const.prodMk measurable_id)

omit [MetricSpace Z] in
lemma restrict_prod (μ : Measure Z) (α : Measure A) [SFinite μ] [SFinite α] (s : Set A) :
    (μ.prod α).restrict (univ ×ˢ s) = μ.prod (α.restrict s) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

theorem compare_balls (μ : Measure Z) (α : Measure A)
    [IsFiniteMeasure μ] [IsFiniteMeasure α] {s : Set A}
    {π : X → Z} (proj : ∀ x y, dist (π x) (π y) ≤ dist x y)
    {g : Z × A → X} (m : Measurable g) (left : ∀ z a, π (g (z,a)) = z)
    {L : ℝ} (pos : 0 ≤ L)
    (lip : ∀ a ∈ s, ∀ z y, dist (g (z,a)) (g (y,a)) ≤ L * dist z y)
    {x : X} {z : Z} (over : π x = z) :
    EquivalentMass (mass ((μ.prod (α.restrict s)).map g) x)
      (mass μ z * mass ((α.restrict s).map (atBase g z)) x) := by
  let T : Set (Z × A) := univ ×ˢ s
  let U := fun r : ℝ ↦ g ⁻¹' closedBall x r ∩ T
  let V := fun r : ℝ ↦ closedBall z r ×ˢ (atBase g z ⁻¹' closedBall x r ∩ s)
  have joint (r : ℝ) :
      mass ((μ.prod (α.restrict s)).map g) x r = (μ.prod α).real (U r) := by
    rw [mass,measureReal_def, Measure.map_apply m measurableSet_closedBall,
      ← restrict_prod, Measure.restrict_apply (m measurableSet_closedBall)]
    rfl
  have pair (r : ℝ) :
      (mass μ z * mass ((α.restrict s).map (atBase g z)) x) r = (μ.prod α).real (V r) := by
    unfold V
    rw [Pi.mul_apply,mass,mass,measureReal_def,measureReal_def,measureReal_def,
      Measure.map_apply (atBase_m m z) measurableSet_closedBall,
      Measure.restrict_apply ((atBase_m m z) measurableSet_closedBall),
      Measure.prod_prod, ENNReal.toReal_mul]
  constructor
  · refine ⟨1,L+1,zero_lt_one,by linarith,?_⟩
    filter_upwards [positive] with r hr
    rw [joint,one_mul,pair]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ⟨y,a⟩ ⟨hx,_,ha⟩
    have hx' : dist (g (y,a)) x ≤ r := hx
    have hy := (proj (g (y,a)) x).trans hx'
    rw [left,over] at hy
    refine ⟨mem_closedBall.mpr (hy.trans ?_),mem_closedBall.mpr ?_,ha⟩
    · nlinarith
    · calc
        dist (g (z,a)) x ≤ dist (g (z,a)) (g (y,a)) + dist (g (y,a)) x :=
          dist_triangle _ _ _
        _ ≤ L*r+r := add_le_add ((lip a ha z y).trans
          (mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact hy) pos)) hx'
        _ = _ := by ring
  · refine ⟨1,L+1,zero_lt_one,by linarith,?_⟩
    filter_upwards [positive] with r hr
    rw [pair,one_mul,joint]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ⟨y,a⟩ ⟨hy,hx,ha⟩
    refine ⟨mem_closedBall.mpr ?_,mem_univ _,ha⟩
    calc
      dist (g (y,a)) x ≤ dist (g (y,a)) (g (z,a)) + dist (g (z,a)) x :=
        dist_triangle _ _ _
      _ ≤ L*r+r := add_le_add ((lip a ha y z).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) pos)) hx
      _ = _ := by ring

end DimensionLift
end

/-! ### GraphTests -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace DimensionLift

/-!
A rational test for local comparability makes it possible to pass
from almost every conditional draw to an assertion on the joint law.
-/

lemma controls_iff {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) (pos : ∀ r, 0 ≤ g r) :
    Controls f g ↔ ∃ (n : ℕ) (s : ℚ), 0 < (s : ℝ) ∧
      ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 (s : ℝ) → f q ≤ (n+1 : ℝ) * g ((n+1 : ℝ)*q) := by
  constructor
  · rintro ⟨a,b,ha,hb,u⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (max a b)
    obtain ⟨t,ht,v⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp u
    obtain ⟨s,hs,hst⟩ := exists_rat_btwn (show 0 < t from ht)
    refine ⟨n,s,hs,?_⟩
    intro q hq
    have h : f q ≤ a * g (b*q) := v ⟨hq.1,hq.2.trans hst⟩
    obtain ⟨h1,h2⟩ := max_le_iff.mp hn
    exact h.trans (mul_le_mul (by linarith)
      (hg (mul_le_mul_of_nonneg_right (by linarith) hq.1.le)) (pos _) (by positivity))
  · rintro ⟨n,s,hs,h⟩
    refine ⟨n+1, (n+1)*2, by positivity, by positivity, ?_⟩
    filter_upwards [positive, (eventually_lt_nhds (half_pos hs)).filter_mono
      nhdsWithin_le_nhds] with r hr hsmall
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show r < 2*r by linarith)
    have u := h q ⟨hr.trans hq,by linarith⟩
    refine (hf hq.le).trans (u.trans (mul_le_mul_of_nonneg_left (hg ?_) (by positivity)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hq'.le (by positivity)

lemma controls_measurable {A : Type*} [MeasurableSpace A] {f g : A → ℝ → ℝ}
    (m : ∀ r, Measurable fun a ↦ f a r) (v : ∀ r, Measurable fun a ↦ g a r)
    (hf : ∀ a, Monotone (f a)) (hg : ∀ a, Monotone (g a)) (pos : ∀ a r, 0 ≤ g a r) :
    MeasurableSet {a | Controls (f a) (g a)} := by
  have eq (a : A) := controls_iff (hf a) (hg a) (pos a)
  simp_rw [eq, setOf_exists]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun s ↦ ?_
  by_cases hs : 0 < (s : ℝ)
  · simp only [hs,true_and,setOf_forall]
    refine MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (m q) (measurable_const.mul (v _))
  · simp [hs]

variable {X A Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MeasurableSpace A] [MeasurableSpace Z]

lemma fibre_measurable {g : Z × A → X} (m : Measurable g)
    (κ : Kernel Z A) [IsFiniteKernel κ] (r : ℝ) :
    Measurable fun p : Z × A ↦ mass ((κ p.1).map (atBase g p.1)) (g p) r := by
  let E := {p : (Z × A) × A | dist (g (p.1.1,p.2)) (g p.1) ≤ r}
  have me : MeasurableSet E :=
    measurableSet_le ((m.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)).dist (m.comp measurable_fst)) measurable_const
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) me
  have eq (p : Z × A) :
      mass ((κ p.1).map (atBase g p.1)) (g p) r =
        ((κ p.1) (Prod.mk p ⁻¹' E)).toReal := by
    rw [mass,measureReal_def,Measure.map_apply (atBase_m m _) measurableSet_closedBall]
    rfl
  simp_rw [eq]
  exact h.ennreal_toReal

omit [BorelSpace X] [SecondCountableTopology X] in
lemma measure_mono_ball (μ : Measure X) [IsFiniteMeasure μ] (x : X) :
    Monotone (mass μ x) := by
  intro a b hab
  exact measureReal_mono (closedBall_subset_closedBall hab)

lemma compare_event {g : Z × A → X} (m : Measurable g)
    (κ η : Kernel Z A) [IsFiniteKernel κ] [IsFiniteKernel η] :
    MeasurableSet {p : Z × A |
      EquivalentMass (mass ((κ p.1).map (atBase g p.1)) (g p))
        (mass ((η p.1).map (atBase g p.1)) (g p))} := by
  have one (k l : Kernel Z A) [IsFiniteKernel k] [IsFiniteKernel l] :=
    controls_measurable (f := fun p : Z × A ↦ mass ((k p.1).map (atBase g p.1)) (g p))
      (g := fun p : Z × A ↦ mass ((l p.1).map (atBase g p.1)) (g p))
      (fibre_measurable m k) (fibre_measurable m l)
      (fun _ ↦ measure_mono_ball _ _) (fun _ ↦ measure_mono_ball _ _)
      (fun _ ↦ mass_nn _ _)
  refine ((one κ η).inter (one η κ)).congr ?_
  ext p
  exact ⟨fun ⟨u,v⟩ ↦ ⟨u,v⟩, fun u ↦ ⟨u.direct,u.reverse⟩⟩

end DimensionLift
end

/-! ### GraphDisintegration -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace DimensionLift

/-! Identify the law used on a fibre as the actual regular conditional law. -/

variable {Ω Z A X : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace A] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace A] [Nonempty A]
    {P : Measure Ω} [IsFiniteMeasure P]

theorem conditional {z : Ω → Z} {w : Ω → A} (mz : Measurable z)
    (mw : Measurable w) {g : Z × A → X} (m : Measurable g) :
    ∀ᵐ y ∂P.map z, condDistrib (fun ω ↦ g (z ω, w ω)) z P y =
      (condDistrib w z P y).map (atBase g y) := by
  let κ := condDistrib w z P
  let K : Kernel Z X := (Kernel.id ×ₖ κ).map g
  let Q := fun ω ↦ (z ω, w ω)
  have mQ : Measurable Q := mz.prodMk mw
  have law : P.map z ⊗ₘ κ = P.map Q := compProd_map_condDistrib mw.aemeasurable
  have e : P.map (fun ω ↦ (z ω, g (z ω, w ω))) = P.map z ⊗ₘ K := by
    let h := fun p : Z × A ↦ (p.1,g p)
    have mh : Measurable h := measurable_fst.prodMk m
    change P.map (h ∘ Q) = _
    rw [← Measure.map_map mh mQ,← law]
    ext s hs
    rw [Measure.map_apply mh hs,Measure.compProd_apply (mh hs),Measure.compProd_apply hs]
    apply lintegral_congr_ae
    filter_upwards with y
    unfold K
    rw [Kernel.map_apply' _ m _ (measurable_prodMk_left hs),
        Kernel.id_prod_apply' κ _ (m (measurable_prodMk_left hs))]
    rfl
  have q := condDistrib_ae_eq_of_measure_eq_compProd z (m.comp mQ).aemeasurable e
  filter_upwards [q] with y hy
  refine hy.trans ?_
  ext s hs
  unfold K
  rw [Kernel.map_apply' _ m _ hs,Kernel.id_prod_apply' κ _ (m hs),
    Measure.map_apply (atBase_m m y) hs]
  rfl

end DimensionLift
end

/-! ### GraphSupport -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace DimensionLift

/-! Positivity at samples for the original and conditional ball masses. -/

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X]

theorem on_support (μ : Measure X) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → 0 < mass μ x r := by
  have s : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  filter_upwards [s] with x hx
  intro r hr
  exact ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
    (measure_ne_top _ _)

variable [BorelSpace X] [StandardBorelSpace X] [Nonempty X]
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsFiniteMeasure P]

theorem conditional_positive {z : Ω → Z} (mz : Measurable z)
    {x : Ω → X} (mx : Measurable x) :
    ∀ᵐ ω ∂P, ∀ᶠ r in small, 0 < mass (condDistrib x z P (z ω)) (x ω) r := by
  let κ := condDistrib x z P
  have one (q : ℚ) : ∀ᵐ ω ∂P,
      0 < (q : ℝ) → 0 < mass (κ (z ω)) (x ω) q := by
    by_cases hq : 0 < (q : ℝ)
    swap
    · exact ae_of_all _ fun _ h ↦ (hq h).elim
    have pos : ∀ᵐ p ∂P.map z ⊗ₘ κ, 0 < mass (κ p.1) p.2 q := by
      apply Measure.ae_compProd_of_ae_ae
      · let g := fun p : Z × X ↦ p.2
        have h : Measurable g := measurable_snd
        have m := fibre_measurable h κ q
        have e (p : Z × X) : (κ p.1).map (atBase g p.1) = κ p.1 := Measure.map_id
        simp_rw [e] at m
        exact measurableSet_lt measurable_const m
      · filter_upwards with y
        filter_upwards [on_support (κ y)] with a ha
        exact ha q hq
    unfold κ at pos
    rw [compProd_map_condDistrib mx.aemeasurable] at pos
    filter_upwards [ae_of_ae_map (mz.prodMk mx).aemeasurable pos] with ω hw
    exact fun _ ↦ hw
  filter_upwards [ae_all_iff.mpr one] with ω hw
  filter_upwards [positive] with r hr
  obtain ⟨q,hq,hqr⟩ := exists_rat_btwn hr
  exact (hw q hq).trans_le (measure_mono_ball _ _ hqr.le)

end DimensionLift
end
