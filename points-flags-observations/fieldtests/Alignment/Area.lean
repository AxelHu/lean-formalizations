import Pullback.Endpoint

/-! # Duality of the two-dimensional area norm -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Alignment
open Paired Pullback
universe u

section Axes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y v : E}

def axis (x : E) := ‖x‖⁻¹ • x

lemma axis_unit (hx : x ≠ 0) : ‖axis x‖ = 1 := (unit x hx).property

lemma scale_axis (x : E) : ‖x‖ • axis x = x := by
  by_cases hx : x = 0
  · simp [hx]
  simp [axis,smul_smul,norm_ne_zero_iff.mpr hx]

lemma read_axis (x : E) : inner ℝ x (axis x) = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [axis,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀
    (norm_ne_zero_iff.mpr hx)]

lemma area_axis (x y : E) : ‖x‖*area (axis x) y = area x y := by
  simpa only [scale_axis,one_smul,mul_one] using
    (area_scale (norm_nonneg x) zero_le_one (axis x) y).symm

lemma orthogonal_read (hv : ‖v‖ = 1) (h : inner ℝ v x = 0) :
    |inner ℝ v y| * ‖x‖ ≤ area x y := by
  by_cases hx : x = 0
  · rw [hx,norm_zero,mul_zero];exact area_nonneg _ _
  have hr : inner ℝ v (axis x) = 0 := by rw [axis,real_inner_smul_right,h,mul_zero]
  have he := abs_real_inner_le_norm v (y - (inner ℝ (axis x) y) • axis x)
  rw [inner_sub_right,real_inner_smul_right,hr,mul_zero,sub_zero,hv,one_mul,
    residual (axis_unit hx)] at he
  rw [mul_comm,← area_axis x y]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

lemma witness (h : 0 < area x y) :
    ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ x v = 0 ∧
      inner ℝ x u * inner ℝ y v = area x y := by
  have hx : x ≠ 0 := by
    intro hh
    rw [hh] at h
    simp [area] at h
  let z := y - (inner ℝ (axis x) y) • axis x
  have hz : ‖z‖ = area (axis x) y := residual (axis_unit hx) y
  have hn : z ≠ 0 := by
    intro he
    rw [← area_axis x y,← hz,he,norm_zero,mul_zero] at h
    exact (lt_irrefl _ h)
  have ho : inner ℝ (axis x) z = 0 := by
    unfold z
    rw [inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,axis_unit hx,one_pow,mul_one,sub_self]
  have hr : inner ℝ (axis x) (axis z) = 0 := by
    rw [show axis z = ‖z‖⁻¹ • z from rfl,real_inner_smul_right,ho,mul_zero]
  refine ⟨axis x,axis z,axis_unit hx,axis_unit hn,?_,?_⟩
  · have he := real_inner_smul_left (axis x) (axis z) ‖x‖
    rwa [scale_axis,hr,mul_zero] at he
  have he := read_axis z
  have he' : inner ℝ y (axis z) = ‖z‖ := by
    calc
      _ = inner ℝ z (axis z) := by
        change _ = inner ℝ (y - (inner ℝ (axis x) y) • axis x) (axis z)
        rw [inner_sub_left,real_inner_smul_left,hr,mul_zero,sub_zero]
      _ = _ := he
  rw [he',hz,read_axis,area_axis]

end Axes

section Scale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {S T : Endo E} {a : ℝ}

lemma nonempty (T : Endo E) : (images T).Nonempty := by
  obtain ⟨x⟩ : Nonempty (UnitProbe E) := have_probe
  exact ⟨_,x.val,x.val,x.property,x.property,rfl⟩

lemma spread_nn (T : Endo E) : 0 ≤ spread T := by
  obtain ⟨x⟩ : Nonempty (UnitProbe E) := have_probe
  exact (area_nonneg _ _).trans (spread_bound T _ _ x.property x.property)

lemma spread_le (h : width T a) : spread T ≤ a := by
  refine csSup_le (nonempty T) ?_
  rintro _ ⟨x,y,hx,hy,rfl⟩
  exact h _ _ hx hy

lemma spread_submul (S T : Endo E) :
    spread (S.comp T) ≤ spread S * spread T := by
  apply spread_le
  intro x y hx hy
  exact ((spread_bound S).all (T x) (T y)).trans (mul_le_mul_of_nonneg_left
    (spread_bound T x y hx hy) (spread_nn _))

lemma spread_lsc : LowerSemicontinuous (spread (E := E)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  rw [isOpen_iff_forall_mem_open]
  intro T h
  obtain ⟨_,⟨x,y,hx,hy,rfl⟩,hl⟩ := exists_lt_of_lt_csSup (nonempty T) h
  have hc : Continuous (fun L : Endo E ↦ area (L x) (L y)) := by
    unfold area
    fun_prop
  exact ⟨{L : Endo E | c < area (L x) (L y)},fun L hL ↦
    (show c < area (L x) (L y) from hL).trans_le (spread_bound L x y hx hy),
    isOpen_lt continuous_const hc,hl⟩

end Scale

section Adjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {S T : Endo E} {a : ℝ} [FiniteDimensional ℝ E]

lemma dual_le (T : Endo E) : spread T ≤ spread (ContinuousLinearMap.adjoint T) := by
  letI := FiniteDimensional.complete ℝ E
  apply spread_le
  intro x y hx hy
  rcases le_or_gt (area (T x) (T y)) 0 with h | h
  · exact h.trans (spread_nn _)
  obtain ⟨u,v,hu,hv,he,hr⟩ := witness h
  let S := ContinuousLinearMap.adjoint T
  have ho : inner ℝ x (S v) = 0 := by
    unfold S
    rw [ContinuousLinearMap.adjoint_inner_right,he]
  have h₁ := abs_real_inner_le_norm y (S v)
  rw [hy,one_mul] at h₁
  have h₂ := orthogonal_read (y := S u) hx ho
  calc
    _ = |inner ℝ x (S u)| * |inner ℝ y (S v)| := by
      unfold S
      rw [← abs_mul,ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right,hr,abs_of_pos h]
    _ ≤ |inner ℝ x (S u)| * ‖S v‖ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
    _ ≤ area (S v) (S u) := h₂
    _ ≤ spread S := spread_bound S v u hv hu

theorem dual_eq (T : Endo E) : spread (ContinuousLinearMap.adjoint T) = spread T := by
  letI := FiniteDimensional.complete ℝ E
  exact le_antisymm ((dual_le _).trans_eq
    (congrArg spread (ContinuousLinearMap.adjoint_adjoint T))) (dual_le T)

end Adjoint

end Alignment
end
