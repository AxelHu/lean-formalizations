import Mathlib.Probability.Independence.Basic
import FiniteRows

/-! ### PairSampling -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory

variable {ι S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {ν : Measure S} {μ : Measure X}

def meanLE (μ : Measure X) (f : X → ℝ) (a : ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) ≤ a

lemma meanLE.sum [Fintype ι] {f : ι → X → ℝ} {a : ι → ℝ}
    (h : ∀ i, meanLE μ (f i) (a i)) :
    meanLE μ (fun x ↦ ∑ i, f i x) (∑ i, a i) := by
  have hi : ∀ i ∈ Finset.univ, Integrable (f i) μ := fun i _ ↦ (h i).1
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  exact Finset.sum_le_sum fun i _ ↦ (h i).2

lemma meanLE.scale {f : X → ℝ} {a c : ℝ} (h : meanLE μ f a) (hc : 0 ≤ c) :
    meanLE μ (fun x ↦ c*f x) (c*a) :=
  ⟨h.1.const_mul c, (integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left h.2 hc)⟩

lemma meanLE.add {f g : X → ℝ} {a b : ℝ} (h : meanLE μ f a) (e : meanLE μ g b) :
    meanLE μ (fun x ↦ f x+g x) (a+b) :=
  ⟨h.1.add e.1, (integral_add h.1 e.1).trans_le (add_le_add h.2 e.2)⟩

lemma meanLE.sampled {f : S → ℝ} (hf : Integrable f ν)
    {b : X → S} (hb : MeasurePreserving b μ ν) :
    meanLE μ (fun x ↦ f (b x)) (∫ s, f s ∂ν) := by
  refine ⟨hb.integrable_comp_of_integrable hf, ?_⟩
  have ha : AEStronglyMeasurable f (μ.map b) := by rw [hb.map_eq]; exact hf.1
  rw [← integral_map hb.measurable.aemeasurable ha, hb.map_eq]

lemma sample_ae {b : X → S} (hb : MeasurePreserving b μ ν)
    {p : S → Prop} (hp : ∀ᵐ s ∂ν, p s) : ∀ᵐ x ∂μ, p (b x) := by
  apply ae_of_ae_map hb.measurable.aemeasurable
  rwa [hb.map_eq]

variable [Fintype ι] [IsProbabilityMeasure μ]

abbrev draws (μ : Measure X) (ι : Type*) [Fintype ι] :=
  Measure.pi (fun _ : ι ↦ μ)

lemma two_draws (μ : Measure X) [IsProbabilityMeasure μ] {i j : ι} (h : i ≠ j) :
    MeasurePreserving (fun x : ι → X ↦ (x i,x j)) (draws μ ι) (μ.prod μ) := by
  have hi : iIndepFun (fun i (x : ι → X) ↦ x i) (draws μ ι) :=
    iIndepFun_pi (X := fun _ : ι ↦ (id : X → X)) (μ := fun _ ↦ μ)
      (fun _ ↦ measurable_id.aemeasurable)
  have e (k : ι) : MeasurePreserving (fun x : ι → X ↦ x k) (draws μ ι) μ :=
    measurePreserving_eval (fun _ ↦ μ) k
  refine ⟨by fun_prop,?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (e i).measurable.aemeasurable
    (e j).measurable.aemeasurable).mp (hi.indepFun h), (e i).map_eq, (e j).map_eq]

end FlagRecovery.Polygon
end

/-! ### EmpiricalCost -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} {D : X → ℝ} {K : X × X → ℝ} {B : ℝ}

def observed (D : X → ℝ) (K : X × X → ℝ) (B : ℝ) (x : Fin N → X) : ℝ :=
  charge (fun _ ↦ (N : ℝ)⁻¹) (fun i ↦ D (x i))
    (fun i j ↦ if i = j then B else K (x i,x j))

lemma means (hN : 0 < N) (hD : Integrable D μ)
    (hK : Integrable K (μ.prod μ)) (hp : 0 ≤ᵐ[μ.prod μ] K) (B : ℝ) :
    meanLE (draws μ (Fin N)) (observed D K B) ((∫ x, D x ∂μ) + B/N +
      ∫ z, K z ∂μ.prod μ) := by
  let M := draws μ (Fin N)
  let q := (N : ℝ)⁻¹
  let V := ∫ z, K z ∂μ.prod μ
  let W := ∫ x, D x ∂μ
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq : 0 ≤ q := (inv_pos.mpr hn).le
  have ho (i : Fin N) : meanLE M (fun x ↦ q * D (x i)) (q*W) :=
    (meanLE.sampled hD (measurePreserving_eval (fun _ ↦ μ) i)).scale hq
  have ht (i j : Fin N) : meanLE M
      (fun x ↦ q * (if i=j then B else K (x i,x j))) (q*((if i=j then B else 0)+V)) := by
    apply meanLE.scale _ hq
    by_cases e : i = j
    · simp only [if_pos e]
      refine ⟨integrable_const _,?_⟩
      rw [integral_const, probReal_univ, one_smul]
      exact le_add_of_nonneg_right (integral_nonneg_of_ae hp)
    simp only [if_neg e,zero_add]
    exact meanLE.sampled hK (two_draws μ e)
  have h := (meanLE.sum ho).add (meanLE.sum fun i ↦ (meanLE.sum (ht i)).scale hq)
  have e (i : Fin N) : (∑ j : Fin N, q*((if i=j then B else 0)+V)) = q*(B+N*V) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have eq : (N : ℝ) * (q * W) + N * (q * (q*(B+N*V))) = W+B/N+V := by
    unfold q
    field_simp
    ring
  rwa [eq] at h

theorem sampled_bound (hN : 0 < N) (hD : Integrable D μ)
    (hK : Integrable K (μ.prod μ)) (hp : 0 ≤ᵐ[μ.prod μ] K)
    {A : ℝ} (h : ∀ᵐ x ∂draws μ (Fin N), A-2/N ≤ observed D K B x) :
    A ≤ (∫ x, D x ∂μ) + (∫ z, K z ∂μ.prod μ) + (B+2)/N := by
  have ho := means hN hD hK hp B
  have he := (integral_mono_ae (integrable_const _) ho.1 h).trans ho.2
  rw [integral_const, probReal_univ, one_smul] at he
  rw [add_div]
  linarith only [he]

end FlagRecovery.Polygon
end

/-! ### EmpiricalList -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X] {μ : Measure X}
    {ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : X → S → ℝ} {N : ℕ}

structure Rows (μ : Measure X) (ν : Measure S) (r : X → S → ℝ) : Prop where
  pos : ∀ x s, 0 ≤ r x s
  unit : ∀ᵐ x ∂μ, Integrable (r x) ν ∧ (∫ s, r x s ∂ν) = 1 ∧
    Integrable (fun s ↦ negMulLog (r x s)) ν
  prod : ∀ᵐ z ∂μ.prod μ, Integrable (fun s ↦ r z.1 s * r z.2 s) ν
  info : Integrable (fun x ↦ loss ν (r x)) μ

omit [IsProbabilityMeasure ν] in
lemma Rows.sample (R : Rows μ ν r) (N : ℕ) :
    ∀ᵐ x ∂draws μ (Fin N), Densities ν (fun i ↦ r (x i)) := by
  have hu : ∀ᵐ x ∂draws μ (Fin N), ∀ i, Integrable (r (x i)) ν ∧
      (∫ s, r (x i) s ∂ν) = 1 ∧ Integrable (fun s ↦ negMulLog (r (x i) s)) ν :=
    ae_all_iff.mpr fun i ↦ sample_ae (measurePreserving_eval (fun _ ↦ μ) i) R.unit
  have hv : ∀ᵐ x ∂draws μ (Fin N), ∀ i j, i ≠ j →
      Integrable (fun s ↦ r (x i) s * r (x j) s) ν := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases e : i = j
    · simp [e]
    filter_upwards [sample_ae (two_draws μ e) R.prod] with x hx _
    exact hx
  filter_upwards [hu,hv] with x hx hy
  exact ⟨fun i ↦ R.pos (x i), fun i ↦ (hx i).1, fun i ↦ (hx i).2.1,
    fun i ↦ (hx i).2.2, hy⟩

def fee (P : Plane) (N : ℕ) (ν : Measure S) (r : X → S → ℝ)
    (c : X × X → ℝ) (z : X × X) := pairFee P N ν (c z) (r z.1) (r z.2)

theorem Rows.estimate (R : Rows μ ν r) (P : Plane) (hN : 0 < N)
    {c : X × X → ℝ} (hc : ∀ z, c z ∈ Icc 0 1)
    (hi : Integrable (fee P N ν r c) (μ.prod μ)) :
    P.A ≤ (∫ x, loss ν (r x) ∂μ) + (∫ z, fee P N ν r c z ∂μ.prod μ) + (P.B+2)/N := by
  have hp : 0 ≤ᵐ[μ.prod μ] fee P N ν r c := by
    filter_upwards with z
    exact add_nonneg (mul_nonneg P.nonneg (hc z).1)
      (mul_nonneg (P.slope_nonneg _) <| mul_nonneg (sub_nonneg.mpr (hc z).2)
      (integral_nonneg fun s ↦ mul_nonneg (R.pos _ s) (R.pos _ s)))
  apply sampled_bound hN R.info hi hp
  filter_upwards [R.sample N] with x D
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  exact D.bound P hn (by simp) (fun _ ↦ (N : ℝ)⁻¹) (fun _ ↦ (inv_pos.mpr hn).le)
    (by simp [hn.ne']) (fun i j ↦ c (x i,x j)) (fun i j ↦ hc (x i,x j))

end FlagRecovery.Polygon
end
