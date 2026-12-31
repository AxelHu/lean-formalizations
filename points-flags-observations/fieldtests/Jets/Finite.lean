import Atlas.Resampling
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact

/-! # Uniform compact control on a space of polynomial tests -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Jets
open LocalTest.Masked.Atlas

section Transfer

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {P : Submodule ℝ (X → ℝ)} {K : Set X}

/-- Qualitative determination on a linear space of functions. -/
def Determines (μ : Measure X) (P : Submodule ℝ (X → ℝ)) : Prop :=
  ∀ f ∈ P, (∀ᵐ x ∂μ, f x = 0) → f = 0

omit [TopologicalSpace X] in
theorem restrict_inj (h : Determines μ P) {T : Set X} (ht : ∀ᵐ x ∂μ, x ∈ T) :
    Function.Injective (fun f : P ↦ fun x : T ↦ f.val x) := by
  intro f g he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply h _ (P.sub_mem f.property g.property)
  filter_upwards [ht] with x hx
  exact sub_eq_zero.mpr (congrFun he ⟨x,hx⟩)

/-- Pointwise almost sure convergence of a bounded-degree family
forces uniform convergence on every compact set, including sets
on which the measure may vanish. -/
theorem compact_transfer (h : Determines μ P) (hp : P.FG)
    (hc : ∀ f ∈ P, Continuous f) (hk : IsCompact K)
    {g : ℕ → X → ℝ} (hg : ∀ i, g i ∈ P)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ g i x) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ x ∈ K, |g i x| < ε := by
  haveI : Module.Finite ℝ P := Module.Finite.iff_fg.mpr hp
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let T := {x | Tendsto (fun i ↦ g i x) atTop (𝓝 0)}
  let r : P →ₗ[ℝ] (T → ℝ) :=
    ⟨⟨fun f x ↦ f.val x,by intros; rfl⟩,by intros; rfl⟩
  let V : ℕ → P := fun i ↦ ⟨g i,hg i⟩
  have hr : Function.Injective r := restrict_inj h hlim
  have hz : Tendsto V atTop (𝓝 0) := by
    apply (LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr hr)).tendsto_nhds_iff.mpr
    exact tendsto_pi_nhds.mpr fun x ↦ x.property
  let s : P →ₗ[ℝ] C(K,ℝ) := {
    toFun f := ⟨fun x ↦ f.val x,(hc _ f.property).comp continuous_subtype_val⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hv := (s.continuous_of_finiteDimensional.tendsto 0).comp hz
  rw [map_zero] at hv
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hv).eventually
    (gt_mem_nhds he)] with i hi
  intro x hx
  exact (ContinuousMap.norm_coe_le_norm (s (V i)) ⟨x,hx⟩).trans_lt hi

end Transfer

section Power

open Finset

variable {X I : Type*} {P : Submodule ℝ (X → ℝ)} {n k : ℕ}

lemma power_continuous [TopologicalSpace X] (h : ∀ f ∈ P, Continuous f) (n : ℕ) :
    ∀ f ∈ P^n, Continuous f := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro f hf
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hf
    exact continuous_const
  | succ n ih =>
    rw [pow_succ]
    intro f hf
    exact Submodule.mul_induction_on (C := Continuous) hf
      (fun a ha b hb ↦ (ih a ha).mul (h b hb)) (fun _ _ hx hy ↦ hx.add hy)

lemma product_mem {Z : Type*} (T : Finset Z) (f : Z → X → ℝ) (h : ∀ z, f z ∈ P) :
    ∏ z ∈ T, f z ∈ P^T.card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,Finset.prod_empty,pow_zero]
    exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  | @insert a t ha ih =>
    rw [card_insert_of_notMem ha,prod_insert ha,pow_succ']
    exact Submodule.mul_mem_mul (h a) ih

variable [Fintype I]

/-- Assemble a homogeneous form in the n-th power of the coordinate
space. The coordinates can already be polynomials of higher degree. -/
theorem form_mem (L : (I → ℝ) [×n]→L[ℝ] ℝ) {u : X → I → ℝ}
    (hu : ∀ j, (fun x ↦ u x j) ∈ P) : (fun x ↦ L (fun _ ↦ u x)) ∈ P^n := by
  classical
  let e := Pi.basisFun ℝ I
  let M := fun q : Fin n → I ↦ (L (e ∘ q)) • (∏ i, fun x ↦ u x (q i))
  have he : (fun x ↦ L (fun _ ↦ u x)) = ∑ q, M q := by
    funext x
    have ht : ∑ j, u x j • e j = u x := by
      simpa only [e,Pi.basisFun_repr] using e.sum_repr (u x)
    have hm := L.map_sum (α := fun _ ↦ I) (fun _ j ↦ u x j • e j)
    rw [ht] at hm
    rw [hm,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro q _
    rw [L.map_smul_univ (fun i ↦ u x (q i)) (fun i ↦ e (q i))]
    simp only [M,Function.comp_def,Pi.smul_apply,Finset.prod_apply,smul_eq_mul,mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro q _
  apply Submodule.smul_mem
  simpa only [card_univ,Fintype.card_fin] using product_mem univ
    (fun i ↦ fun x ↦ u x (q i)) (fun i ↦ hu (q i))

end Power

section Clear

open Finset

variable {X I : Type*} {P : Submodule ℝ (X → ℝ)} {n k : ℕ}

variable [Fintype I] {q : X → ℝ} {u : X → I → ℝ}
    {p : FormalMultilinearSeries ℝ (I → ℝ) ℝ}

/-- Homogenize before evaluating. This remains a global polynomial
even at poles of the rational coordinate chart. -/
def cleared (p : FormalMultilinearSeries ℝ (I → ℝ) ℝ) (n : ℕ) (q : X → ℝ)
    (u : X → I → ℝ) :=
  ∑ k ∈ range n, q^(n-k) * (fun x ↦ p k (fun _ ↦ u x))

theorem cleared_mem (p : FormalMultilinearSeries ℝ (I → ℝ) ℝ) (n : ℕ)
    (hq : q ∈ P) (hu : ∀ i, (fun x ↦ u x i) ∈ P) :
    cleared p n q u ∈ P^n := by
  apply Submodule.sum_mem
  intro k hk
  have h := Submodule.mul_mem_mul (P.pow_mem_pow hq (n-k)) (form_mem (p k) hu)
  rwa [← pow_add,Nat.sub_add_cancel (mem_range.mp hk).le] at h

omit [Fintype I] in
lemma cleared_eq {x : X} {v : I → ℝ} (he : u x = q x • v) :
    cleared p n q u x = (q x)^n * p.partialSum n v := by
  unfold cleared FormalMultilinearSeries.partialSum
  rw [Finset.sum_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [Pi.mul_apply,Pi.pow_apply,he]
  rw [(p k).map_smul_univ (fun _ ↦ q x) (fun _ ↦ v),Finset.prod_const,card_univ,
    Fintype.card_fin,smul_eq_mul,← mul_assoc,← pow_add,Nat.sub_add_cancel (mem_range.mp hk).le]

end Clear

end LocalTest.Masked.Jets
end
