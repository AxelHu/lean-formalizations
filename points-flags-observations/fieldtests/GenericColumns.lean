import AnalyticDirections
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! ### SharpMinor -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! A scalar analytic minor continuing any independent set. -/

open Submodule Finset

variable {T W : Type} [Fintype T] [DecidableEq T] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [Fintype T] [FiniteDimensional ℝ W] in
theorem coordinate {v : T → W} (hv : LinearIndependent ℝ v) (j : T) :
    ∃ f : W →ₗ[ℝ] ℝ, ∀ i, f (v i) = if i = j then 1 else 0 := by
  obtain ⟨g, hg, hk⟩ := exists_le_ker_of_notMem (hv.notMem_span j)
  refine ⟨(g (v j))⁻¹ • g, fun i => ?_⟩
  by_cases he : i = j
  · subst i
    simp [hg]
  have hx : g (v i) = 0 := hk (subset_span (Set.mem_image_of_mem v he))
  simp [he, hx]

theorem det_line (m : ℝ → Matrix T T ℝ) (t : ℝ)
    (ha : ∀ i j, AnalyticAt ℝ (fun u => m u i j) t) :
    AnalyticAt ℝ (fun u => (m u).det) t := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  exact fun _ _ => ha _ _

theorem minor (v : ℝ → T → W) (ha : ∀ t i, AnalyticAt ℝ (fun u => v u i) t)
    {a : ℝ} (hv : LinearIndependent ℝ (v a)) :
    ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ g a ≠ 0 ∧
      ∀ u, g u ≠ 0 → LinearIndependent ℝ (v u) := by
  choose f hf using coordinate hv
  let L : W →ₗ[ℝ] (T → ℝ) := LinearMap.pi f
  let m := fun u => Matrix.of (fun i => L (v u i))
  have h₁ : m a = (1 : Matrix T T ℝ) := by
    ext i j
    rw [Matrix.one_apply]
    exact hf j i
  refine ⟨fun u => (m u).det, ?_, by simp only [h₁, Matrix.det_one, ne_eq, one_ne_zero, not_false_eq_true], ?_⟩
  · intro t _
    apply det_line
    intro i j
    exact ((f j).toContinuousLinearMap.analyticAt _).comp (ha t i)
  · intro u hu
    exact LinearIndependent.of_comp L (Matrix.linearIndependent_rows_of_det_ne_zero
      (A := m u) hu)

end SharpProbe
end

/-! ### SharpGeneric -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Every independent set appearing anywhere on a chart with analytic
lines appears at one common point. The connecting lines may depend
on their endpoints. -/

open Finset Filter Topology
variable {X V W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {P : X → V → W} {Ω : Set X}

def Joined (P : X → V → W) (Ω : Set X) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, ∃ γ : ℝ → X,
    γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ Ω) ∧ ∀ t i, AnalyticAt ℝ (fun u => P (γ u) i) t

theorem simultaneous (hj : Joined P Ω) (hn : Ω.Nonempty)
    (K : Finset (Finset V)) (h : ∀ S ∈ K, ∃ x ∈ Ω, Strong (P x) S) :
    ∃ x ∈ Ω, ∀ S ∈ K, Strong (P x) S := by
  induction K using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hn
    exact ⟨x, hx, by simp⟩
  | @insert T K _ ih =>
    obtain ⟨x, hx, h₁⟩ := ih (fun S hS => h S (mem_insert_of_mem hS))
    obtain ⟨y, hy, h₂⟩ := h T (mem_insert_self _ _)
    obtain ⟨γ, hx', hy', hs, ha⟩ := hj x hx y hy
    have keep (S : Finset V) (hS : S ∈ K) :
        ∀ᶠ t in 𝓝 (0 : ℝ), Strong (P (γ t)) S := by
      have hi : Strong (P (γ 0)) S := by rw [hx']; exact h₁ S hS
      obtain ⟨g, hg, hv, hr⟩ := minor (a := 0) (fun t (i : S) => P (γ t) i.val)
        (fun t i => ha t i.val) hi
      exact ((hg _ (Set.mem_univ _)).continuousAt.eventually_ne hv).mono hr
    have many : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ S ∈ K, Strong (P (γ t)) S :=
      (eventually_all_finite K.finite_toSet).mpr keep
    have hi : Strong (P (γ 1)) T := by rw [hy']; exact h₂
    obtain ⟨g, hg, hv, hr⟩ := minor (a := 1) (fun t (i : T) => P (γ t) i.val)
      (fun t i => ha t i.val) hi
    by_contra bad
    have he : g =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [many] with t ht
      by_contra ht'
      apply bad
      refine ⟨γ t, hs t, ?_⟩
      intro S hS
      rcases mem_insert.mp hS with rfl | hS
      · exact hr t ht'
      · exact ht S hS
    exact hv (congrFun (hg.eq_of_eventuallyEq (fun _ _ => analyticAt_const) he) 1)

variable [Fintype V]

theorem generic_point (hj : Joined P Ω) (hn : Ω.Nonempty) :
    ∃ x ∈ Ω, ∀ S, (∃ y ∈ Ω, Strong (P y) S) ↔ Strong (P x) S := by
  let K := univ.filter fun S => ∃ y ∈ Ω, Strong (P y) S
  obtain ⟨x, hx, h⟩ := simultaneous hj hn K (fun _ hs => (mem_filter.mp hs).2)
  exact ⟨x, hx, fun S => ⟨fun hs => h S (mem_filter.mpr ⟨mem_univ _, hs⟩),
    fun hs => ⟨x, hx, hs⟩⟩⟩

end SharpProbe
end

/-! ### SharpChartRank -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! All differential ranks on the full affine chart. -/

open Finset
open scoped Matrix.Norms.Operator

variable {d k : ℕ}

theorem tangent_analytic {U W : Type} [NormedRing U] [NormedAlgebra ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {H : U → W} {Y : U} (h : AnalyticAt ℝ H Y) (X : U) :
    AnalyticAt ℝ (fun A => fderiv ℝ H A (A * X)) Y := by
  let B := ContinuousLinearMap.id ℝ (U →L[ℝ] W)
  have h₁ : AnalyticAt ℝ (fun A => A * X) Y := analyticAt_id.fun_mul analyticAt_const
  exact (B.analyticAt_bilinear _).comp (h.fderiv.prod h₁)

variable {H : Mat d → Fin k → ℝ}

theorem chart_joined (ha : ∀ Y ∈ cell d, AnalyticAt ℝ H Y) :
    Joined (tangent direction H) (cell d) := by
  intro X hx Y hy
  let γ := fun t : ℝ => X + t • (Y - X)
  have he (t : ℝ) : γ t ∈ cell d := by
    constructor
    · intro i
      simp [γ, hx.1, hy.1]
    · intro i j h
      simp [γ, hx.2 i j h, hy.2 i j h]
  refine ⟨γ, by simp [γ], by simp [γ], he, ?_⟩
  intro t i
  have hγ : AnalyticAt ℝ γ t := analyticAt_const.fun_add
    (analyticAt_id.fun_smul analyticAt_const)
  exact (tangent_analytic (ha _ (he t)) (direction i)).comp hγ

theorem chart_rank (ha : ∀ Y ∈ cell d, AnalyticAt ℝ H Y) :
    ∃ r, RankLaw r ∧ Free r = chartFamily direction (cell d) H := by
  obtain ⟨Y, _, hh⟩ := generic_point (chart_joined ha) ⟨1, one_mem _⟩
  refine ⟨Columns.rk (tangent direction H Y), Columns.linear_rank _, ?_⟩
  funext S
  exact propext ((strong_free _ S).symm.trans (hh S).symm)

def height {V : Type} (I : Finset V → Prop) (T : Finset V) : ℕ :=
  (T.powerset.filter I).sup Finset.card

theorem height_eq {V : Type} [DecidableEq V] {r : Table V} (hr : RankLaw r) (T : Finset V) :
    height (Free r) T = r T := by
  apply le_antisymm
  · apply Finset.sup_le
    intro S hs
    obtain ⟨hsub, hfree⟩ := mem_filter.mp hs
    exact le_trans (le_of_eq hfree.symm) (hr.mono (mem_powerset.mp hsub))
  have hrem : Removable (fun _ : Finset V => True) (fun _ => 0) := by
    intro U _ h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx, fun _ _ => le_rfl, trivial⟩
  obtain ⟨f, _, h⟩ := plan (E := T) hrem trivial
  have hf := h r hr
  rw [hf.full]
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hf.sub, hf.free⟩)

def genericRank (H : Mat d → Fin k → ℝ) :=
  height (chartFamily direction (cell d) H)

theorem generic_law (ha : ∀ Y ∈ cell d, AnalyticAt ℝ H Y) :
    RankLaw (genericRank H) ∧ Free (genericRank H) = chartFamily direction (cell d) H := by
  obtain ⟨r, hr, he⟩ := chart_rank ha
  have h : genericRank H = r := by
    unfold genericRank
    rw [← he]
    exact funext (height_eq hr)
  rw [h]
  exact ⟨hr, he⟩

end SharpProbe
end
