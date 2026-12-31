import Atlas.Prediction
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-! # A stationary spanning criterion and the affine point predictor -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Atlas

section Spread

open MeasureTheory
open scoped ENNReal
variable {X J : Type*} [MeasurableSpace X] [Fintype J] {μ : Measure X}
    [IsFiniteMeasure μ] {v : X → J → ℝ}

/-- No single hyperplane contains the law. Positive mass in a hyperplane
is allowed. This definition also works with arbitrary choices of signs. -/
def Spans (μ : Measure X) (v : X → J → ℝ) : Prop :=
  ∀ b : J → ℝ, (∀ᵐ x ∂μ, b ⬝ᵥ v x = 0) → b = 0

/-- A fixed positive fraction witnesses every normalised linear error.
Only outer measures of the witnessing sets are needed. -/
theorem Spans.uniform (h : Spans μ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : J → ℝ, ‖b‖ = 1 →
      c ≤ μ.real {x | c ≤ |b ⬝ᵥ v x|} := by
  by_contra! hf
  let r (n : ℕ) := (1/2:ℝ)^n
  have hr (n) : 0 < r n := by unfold r; positivity
  choose b hb hm using fun n => hf (r n) (hr n)
  let E (n : ℕ) := {x | r n ≤ |b n ⬝ᵥ v x|}
  have hsum : (∑' n, μ (E n)) ≠ ∞ := by
    have hle : (∑' n, μ (E n)) ≤ ∑' n, ENNReal.ofReal (r n) :=
      ENNReal.tsum_le_tsum fun n =>
        ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr (hm n)).le
    refine ne_of_lt (hle.trans_lt ?_)
    simp only [r,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)))
  have hmem (n) : b n ∈ Metric.sphere (0 : J → ℝ) 1 := by
    simpa [Metric.mem_sphere] using hb n
  obtain ⟨a,ha,φ,hφ,ht⟩ := (isCompact_sphere _ _).tendsto_subseq hmem
  have he : a = 0 := by
    apply h
    filter_upwards [ae_eventually_notMem hsum] with x hx
    have h₁ : Continuous (fun u : J → ℝ => |u ⬝ᵥ v x|) :=
      (continuous_id.dotProduct continuous_const).abs
    have h₂ : Tendsto r atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h₃ : |a ⬝ᵥ v x| ≤ 0 := le_of_tendsto_of_tendsto
      ((h₁.tendsto a).comp ht) (h₂.comp hφ.tendsto_atTop)
      ((hφ.tendsto_atTop.eventually hx).mono fun n hn => (lt_of_not_ge hn).le)
    exact abs_nonpos_iff.mp h₃
  simp [he] at ha

end Spread

section Gauge

open MeasureTheory
open scoped ENNReal
variable {X J : Type*} [MeasurableSpace X] [Fintype J] {μ : Measure X}
    [IsFiniteMeasure μ] {v : X → J → ℝ}

/-- Norming a finite-dimensional row by sets of fixed positive mass.
If the exceptional set has mass less than c, the row norm is at most K/c. -/
theorem Spans.gauge (h : Spans μ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : Set X), μ.real E < c → ∀ b : J → ℝ, ∀ K : ℝ, 0 ≤ K →
      (∀ x ∉ E, |b ⬝ᵥ v x| ≤ K) → c * ‖b‖ ≤ K := by
  obtain ⟨c,hc,hr⟩ := h.uniform
  refine ⟨c,hc,?_⟩
  intro E hE b K hk hb
  by_cases hz : b = 0
  · simpa [hz] using hk
  have hp := norm_pos_iff.mpr hz
  have hu : ‖‖b‖⁻¹ • b‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  by_contra! hf
  refine hE.not_ge ((hr _ hu).trans (measureReal_mono ?_))
  intro x hx
  change c ≤ |(‖b‖⁻¹ • b) ⬝ᵥ v x| at hx
  rw [smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),
    le_inv_mul_iff₀ hp,mul_comm] at hx
  by_contra h'
  exact (hf.not_ge (hx.trans (hb x h')))

omit [MeasurableSpace X] in
theorem eval_bound (b v : J → ℝ) : |b ⬝ᵥ v| ≤ Fintype.card J * (‖b‖ * ‖v‖) := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : J, ‖b‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm b i) (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp

end Gauge

section Hull

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

open Matrix

variable {A Y J : Type*} [MeasurableSpace A] [MeasurableSpace Y] [Fintype J]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y} {z : Y → J → ℝ}
omit [MeasurableSpace Y] in
/-- The smallest linear space carrying the law is invariant under
almost every generator.  No measurable choice of representatives
of the lines is needed. -/
theorem hull (p : Measure A) [IsProbabilityMeasure p] (M : A → Square J)
    (he : ∀ᵐ w ∂iid p, ∃ c : ℝ, M (w 0) *ᵥ z (v (tailSeq 1 w)) = c • z (v w)) :
    ∃ W : Submodule ℝ (J → ℝ), (∀ᵐ w ∂iid p, z (v w) ∈ W) ∧
      (∀ Z : Submodule ℝ (J → ℝ), (∀ᵐ w ∂iid p, z (v w) ∈ Z) → W ≤ Z) ∧
      (∀ᵐ a ∂p, ∀ u ∈ W, M a *ᵥ u ∈ W) := by
  let S : Set (Submodule ℝ (J → ℝ)) := {Z | ∀ᵐ w ∂iid p, z (v w) ∈ Z}
  have hs : S.Nonempty := ⟨⊤,ae_of_all _ fun _ => Submodule.mem_top⟩
  let dim (Z : Submodule ℝ (J → ℝ)) := Module.finrank ℝ Z
  obtain ⟨_,⟨W,hW,rfl⟩,hmin⟩ := wellFounded_lt.has_min (dim '' S) (hs.image dim)
  change ∀ᵐ w ∂iid p, z (v w) ∈ W at hW
  have h (Z : Submodule ℝ (J → ℝ)) (hZ : ∀ᵐ w ∂iid p, z (v w) ∈ Z) : W ≤ Z := by
    have hin : W ⊓ Z ∈ S := hW.and hZ
    by_contra hn
    exact hmin _ (mem_image_of_mem dim hin) (Submodule.finrank_lt_finrank_of_lt
      (inf_lt_left.mpr hn))
  refine ⟨W,hW,h,?_⟩
  have hpre : MeasurePreserving (fun z : A × (ℕ → A) => prepend z.1 z.2)
      (p.prod (iid p)) (iid p) := ⟨measurable_prepend,iid_prepend p⟩
  have h₁ : ∀ᵐ w ∂iid p, M (w 0) *ᵥ z (v (tailSeq 1 w)) ∈ W := by
    filter_upwards [he,hW] with w hw hv
    obtain ⟨c,hc⟩ := hw
    rw [hc]
    exact W.smul_mem _ hv
  filter_upwards [Measure.ae_ae_of_ae_prod (hpre.quasiMeasurePreserving.ae h₁)] with a ha
  apply h (W.comap (M a).mulVecLin)
  filter_upwards [ha] with w hw
  have ht : tailSeq 1 (prepend a w) = w := by
    funext i
    simp [tailSeq,prepend]
  rw [ht] at hw
  exact hw

end Hull

section Invariant

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

open Matrix

variable {A Y J : Type*} [MeasurableSpace A] [MeasurableSpace Y] [Fintype J]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y} {z : Y → J → ℝ}
/-- For affine coordinates, only subspaces meeting the affine chart
are forbidden. For projective coordinates ordinary irreducibility suffices. -/
def FullOn (p : Measure A) (M : A → Square J) (z : Y → J → ℝ) : Prop :=
  ∀ W : Submodule ℝ (J → ℝ), (∃ y, z y ∈ W) →
    (∀ᵐ a ∂p, ∀ u ∈ W, M a *ᵥ u ∈ W) → W = ⊤

omit [MeasurableSpace Y] [IsProbabilityMeasure p] in
theorem full_of_irreducible (M : A → Square J)
    (hi : ∀ W : Submodule ℝ (J → ℝ), (∀ᵐ a ∂p, ∀ u ∈ W, M a *ᵥ u ∈ W) →
      W = ⊥ ∨ W = ⊤)
    (hu : ∀ y, ‖z y‖ = 1) : FullOn p M z := by
  rintro W ⟨y,hy⟩ h
  refine (hi W h).resolve_left ?_
  intro he
  rw [he,Submodule.mem_bot] at hy
  simpa [hy] using hu y

theorem FullOn.spans {M : A → Square J} (h : FullOn p M z)
    (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, ∃ c : ℝ, M (w 0) *ᵥ z (v (tailSeq 1 w)) = c • z (v w)) :
    Spans ((iid p).map v) z := by
  classical
  obtain ⟨W,hW,hw,hm⟩ := hull p M he
  obtain ⟨w,hx⟩ := hW.exists
  have ht := h W ⟨v w,hx⟩ hm
  intro b hb
  let Z : Submodule ℝ (J → ℝ) :=
    { carrier := {x | b ⬝ᵥ x = 0}
      zero_mem' := dotProduct_zero _
      add_mem' := by
        intro x y hx hy
        exact (dotProduct_add b x y).trans (by rw [hx,hy,add_zero])
      smul_mem' := by
        intro c x hx
        exact (dotProduct_smul c b x).trans (by rw [hx,smul_zero]) }
  have hZ := hw Z (ae_of_ae_map hv.aemeasurable hb)
  rw [ht] at hZ
  funext j
  have hj : b ⬝ᵥ (Pi.single j 1) = 0 := hZ (show Pi.single j 1 ∈ ⊤ from Submodule.mem_top)
  simpa [dotProduct_single] using hj

end Invariant

section Affine

open MeasureTheory
open scoped ENNReal

open Matrix

variable {Y I G : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [Fintype I] [DecidableEq I] [Group G] [MulAction G Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {g : G → Basis I}
/-- Homogeneous coordinates, with the origin represented by a basis vector.
The law need not have a first moment. No random matrix estimates enter. -/
theorem affine {v : Y → I → ℝ} (o : Y) (t : I)
    (ht : ∀ x, v x t = 1) (ho : v o = Pi.single t 1)
    (hd : ∀ x y, dist x y = ‖v x - v y‖)
    (hm : ∀ P x, (g P : Square I) *ᵥ v x = v (P • x))
    (hs : Spans μ v) : Transfer g μ := by
  obtain ⟨c,hc,h⟩ := hs.gauge
  intro δ hδ
  let d : ℝ := Fintype.card I
  have hd' : 0 ≤ d := Nat.cast_nonneg _
  let η := δ * c / (2*d+1)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,c,fun Q => Q • o,hη,hc,?_⟩
  intro P Q hQ y hy
  let A := (g P : Square I)
  let D := ((g P)⁻¹ * g Q : Basis I).val
  have hz : ‖D.col t‖ ≤ 2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr (fun i => hQ.1 i t)
  have he : A *ᵥ D.col t = v (Q • o) := by
    have hz' : D *ᵥ v o = D.col t := by rw [ho,mulVec_single]; simp
    rw [← hz',mulVec_mulVec]
    have hh : A * D = (g Q).val := by
      unfold A D
      rw [← Units.val_mul,mul_inv_cancel_left]
    rw [hh,hm]
  let b (i : I) := A i - (v y i) • A t
  have eq (z : I → ℝ) (w : Y) (h' : A *ᵥ z = v w) (i : I) :
      b i ⬝ᵥ z = (v w - v y) i := by
    unfold b
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    change (A *ᵥ z) i - v y i * (A *ᵥ z) t = _
    rw [h',ht,mul_one,Pi.sub_apply]
  by_contra! hbad
  have hb (i : I) : c * ‖b i‖ ≤ η := by
    apply h _ hbad _ _ hη.le
    intro x hx
    rw [eq _ _ (hm P x)]
    have hle := lt_of_not_ge (show ¬ η ≤ dist (P • x) y from hx)
    rw [hd] at hle
    exact (norm_le_pi_norm _ i).trans hle.le
  have hlt : dist (Q • o) y ≤ d * (η / c * 2) := by
    rw [hd]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ d * (η / c * 2))).mpr
    intro i
    rw [← eq _ _ he,Real.norm_eq_abs]
    exact (eval_bound _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ((le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hb i)) hz
        (norm_nonneg _) (by positivity)) hd')
  have hfin : d * (η / c * 2) < δ := by
    unfold η
    field_simp
    linarith
  exact (not_lt.mpr hy) (hlt.trans_lt hfin)

end Affine

section Point

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

open Matrix

variable {Y I G : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [Fintype I] [DecidableEq I] [Group G] [MulAction G Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {g : G → Basis I}
/-- The homogeneous affine specialisation of the invariant-space test.
There is no requirement on the invariant hyperplane at infinity. -/
theorem points {A : Type*} [MeasurableSpace A]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}
    {v : (ℕ → A) → Y} {z : Y → I → ℝ} (o : Y) (t : I)
    (ht : ∀ x, z x t = 1) (ho : z o = Pi.single t 1)
    (hd : ∀ x y, dist x y = ‖z x - z y‖)
    (hm : ∀ P x, (g P : Square I) *ᵥ z x = z (P • x))
    (hi : FullOn p (fun a => (g (L a)).val) z)
    (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) :
    Transfer g ((iid p).map v) := by
  apply affine o t ht ho hd hm
  apply hi.spans hv
  filter_upwards [he] with w hw
  exact ⟨1,by rw [hw,hm,one_smul]⟩

end Point

end LocalTest.Masked.Atlas
end
