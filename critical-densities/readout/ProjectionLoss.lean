import GeometricInput
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.ByContra
import InformationFraction
import Mathlib.Analysis.Real.Pi.Bounds

/-! ### ReadScalar -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! Positive scalar changes preserve the two geometric inputs.
The action is on the representation, with column-vector conventions. -/

open FlagRecovery.Barrier.Irreducible

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {T : I → V →ₗ[ℝ] V}

theorem strong_scale (hs : Strong T) {r : I → ℝ} (hr : ∀ i, 0 < r i) :
    Strong (fun i => r i • T i) := by
  intro F hF hproper hinv
  apply hs F hF hproper
  intro i v hv
  obtain ⟨W,hw,hv'⟩ := hinv i hv
  change r i • T i v ∈ W at hv'
  have hm := W.smul_mem (r i)⁻¹ hv'
  rw [inv_smul_smul₀ (hr i).ne'] at hm
  exact ⟨W,hw,hm⟩

theorem product_scale (T : I → V →ₗ[ℝ] V) (r : I → ℝ) (u : List I) (x : V) :
    product (fun i => r i • T i) u x = (u.map r).prod • product T u x := by
  induction u with
  | nil => simp [product]
  | cons i v ih =>
    simp only [product, LinearMap.comp_apply, LinearMap.smul_apply, ih,
      map_smul, smul_smul, List.map_cons, List.prod_cons]
    rw [mul_comm]

theorem rank_scale (ht : RankOneLimit T) {r : I → ℝ} (hr : ∀ i, 0 < r i) :
    RankOneLimit (fun i => r i • T i) := by
  obtain ⟨w,c,f,z,hc,hf,hz,hlim⟩ := ht
  have hp (u : List I) : 0 < (u.map r).prod := by
    induction u with
    | nil => simp
    | cons i v ih =>
      rw [List.map_cons, List.prod_cons]
      exact mul_pos (hr i) ih
  refine ⟨w,fun n => c n / ((w n).map r).prod,f,z,
    fun n => div_pos (hc n) (hp _),hf,hz,?_⟩
  intro x
  simp only [product_scale, smul_smul, div_mul_cancel₀ _ (hp _).ne']
  exact hlim x

end CriticalReadout
end

/-! ### ReadLift -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! Use both unit representatives of a projective point, with the
Poisson correction absorbed in their lengths. This permits a lift
without any continuous choice of signs. -/

open FlagRecovery.Barrier.Irreducible Real

variable {V I S : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Lift (T : I → V →ₗ[ℝ] V) (ξ : S → I → ℝ) where
  point : S → V
  narrow : ∃ l L : ℝ, 0 < l ∧ ∀ s, l ≤ ‖point s‖ ∧ ‖point s‖ ≤ L
  step : S → I → S
  action : ∀ s i, T i (point s) = exp (ξ s i) • point (step s i)

namespace Lift

variable {T : I → V →ₗ[ℝ] V} {ξ : S → I → ℝ}

theorem bounded [Nonempty S] (v : Lift T ξ) : Annulus (closure (Set.range v.point)) := by
  obtain ⟨l,L,hl,hb⟩ := v.narrow
  refine ⟨(Set.range_nonempty v.point).mono subset_closure, isClosed_closure, l,L,hl,?_⟩
  have h1 : Set.range v.point ⊆ {x : V | l ≤ ‖x‖} := by
    rintro _ ⟨s,rfl⟩
    exact (hb s).1
  have h2 : Set.range v.point ⊆ {x : V | ‖x‖ ≤ L} := by
    rintro _ ⟨s,rfl⟩
    exact (hb s).2
  intro x hx
  exact ⟨closure_minimal h1 (isClosed_le continuous_const continuous_norm) hx,
    closure_minimal h2 (isClosed_le continuous_norm continuous_const) hx⟩

theorem varies [Nonempty S] [FiniteDimensional ℝ V]
    (v : Lift T ξ) (dim : 1 < Module.finrank ℝ V) (hs : Strong T) (ht : RankOneLimit T)
    (c : I → ℝ) : ∃ s i, ξ s i ≠ c i := by
  by_contra! heq
  let r (i : I) := exp (-c i)
  have hr (i : I) : 0 < r i := exp_pos _
  apply no_annulus dim (strong_scale hs hr) (rank_scale ht hr) v.bounded
  intro i
  have hinv : Set.MapsTo (⇑(r i • T i)) (Set.range v.point) (Set.range v.point) := by
    rintro _ ⟨s,rfl⟩
    refine ⟨v.step s i,?_⟩
    rw [LinearMap.smul_apply, v.action, heq, smul_smul]
    simp only [r, ← exp_add, neg_add_cancel, exp_zero, one_smul]
  exact hinv.closure (LinearMap.continuous_of_finiteDimensional _)

end Lift

end CriticalReadout
end

/-! ### ReadStrict -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! Under a full-support law on lifted states and letters, an ordinary
letter score cannot explain the full volume fluctuation. -/

open FlagRecovery.Barrier.Irreducible MeasureTheory Real

variable {V I S : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Nonempty S] [MeasurableSpace S] [TopologicalSpace S]
  [MeasurableSpace I] [TopologicalSpace I]
variable {T : I → V →ₗ[ℝ] V} {ξ : S → I → ℝ}

omit [Nonempty S] [TopologicalSpace S] [TopologicalSpace I] in
lemma gram (μ : Measure (S × I)) (z g : S × I → ℝ) (a σ J : ℝ)
    (hz : Integrable (fun x => z x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hzg : Integrable (fun x => z x * g x) μ)
    (h1 : ∫ x, z x ^ 2 ∂μ = σ ^ 2) (h2 : ∫ x, g x ^ 2 ∂μ = J)
    (h3 : ∫ x, z x * g x ∂μ = a * σ) :
    Integrable (fun x => (a * z x - σ * g x) ^ 2) μ ∧
    (∫ x, (a * z x - σ * g x) ^ 2 ∂μ) = σ ^ 2 * (J - a ^ 2) := by
  have he : ∀ x, (a * z x - σ * g x) ^ 2 =
      a ^ 2 * z x ^ 2 - (2*a*σ) * (z x * g x) + σ ^ 2 * g x ^ 2 := by
    intro x
    ring
  have hsub : Integrable (fun x => a ^ 2 * z x ^ 2 - (2*a*σ) * (z x * g x)) μ :=
    (hz.const_mul _).sub (hzg.const_mul _)
  simp_rw [he]
  refine ⟨hsub.add (hg.const_mul _), ?_⟩
  rw [integral_add hsub (hg.const_mul (σ ^ 2)),
      integral_sub (hz.const_mul (a ^ 2)) (hzg.const_mul (2*a*σ)),
      integral_const_mul, integral_const_mul, integral_const_mul, h1, h2, h3]
  ring

/-- The law can be the product of the stationary lifted law on its
support and the positive letter distribution. -/
theorem strict_letter (v : Lift T ξ) (dim : 1 < Module.finrank ℝ V)
    (hs : Strong T) (ht : RankOneLimit T)
    (μ : Measure (S × I)) [μ.IsOpenPosMeasure]
    (g : I → ℝ) (a σ J : ℝ) (hJ : 0 < J)
    (cz : Continuous (Function.uncurry ξ)) (cg : Continuous g)
    (hz : Integrable (fun x => ξ x.1 x.2 ^ 2) μ) (hg : Integrable (fun x => g x.2 ^ 2) μ)
    (hzg : Integrable (fun x => ξ x.1 x.2 * g x.2) μ)
    (h1 : ∫ x, ξ x.1 x.2 ^ 2 ∂μ = σ ^ 2) (h2 : ∫ x, g x.2 ^ 2 ∂μ = J)
    (h3 : ∫ x, ξ x.1 x.2 * g x.2 ∂μ = a * σ) :
    a ^ 2 < J := by
  by_cases ha : a = 0
  · simpa only [ha, sq, zero_mul] using hJ
  obtain ⟨s,i,hne⟩ := v.varies dim hs ht (fun i => σ * g i / a)
  have hx : (a * ξ s i - σ * g i) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    intro heq
    exact hne ((eq_div_iff ha).mpr ((mul_comm _ _).trans heq))
  obtain ⟨hi,he⟩ := gram μ (Function.uncurry ξ) (fun x => g x.2) a σ J hz hg hzg h1 h2 h3
  have hc : Continuous (fun x : S × I => (a * Function.uncurry ξ x - σ * g x.2) ^ 2) :=
    ((continuous_const.mul cz).sub
    (continuous_const.mul (cg.comp continuous_snd))).pow 2
  have hpos := integral_pos_of_integrable_nonneg_nonzero (x := (s,i)) hc hi
    (fun _ => sq_nonneg _) hx
  rw [he] at hpos
  exact sub_pos.mp (pos_of_mul_pos_right hpos (sq_nonneg _))

theorem strict_retained {J a : ℝ} (h : a ^ 2 < J) : retained J a < π / 4 * J := by
  unfold retained
  nlinarith [Real.pi_gt_three]

end CriticalReadout
end
