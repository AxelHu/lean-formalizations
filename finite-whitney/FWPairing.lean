import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace FiniteWhitney

section
variable {D H : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One vector realizes every demand simultaneously. The demand space
may be algebraic, without any chosen topology. In the labelled test
it is the space of finitely supported combinations of row equations. -/
theorem simultaneous_pairing (V : D →ₗ[ℝ] H) (p : D →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∀ x, p x ^ 2 ≤ c ^ 2 * ‖V x‖ ^ 2) ↔
    ∃ u : H, ‖u‖ ≤ c ∧ ∀ x, inner ℝ u (V x) = p x := by
  constructor
  · intro h
    have hbound (x : D) : ‖p x‖ ≤ c * ‖V x‖ := by
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hc (norm_nonneg _)),
        sq_abs, mul_pow]
      exact h x
    have hp (x y : D) (he : V x = V y) : p x = p y := by
      have ha := hbound (x-y)
      rw [map_sub, map_sub, he, sub_self, norm_zero, mul_zero] at ha
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ha (norm_nonneg _)))
    have hs : Function.Surjective V.rangeRestrict := by
      rintro ⟨y,x,rfl⟩
      exact ⟨x,rfl⟩
    obtain ⟨A,hA⟩ := V.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hs)
    have hA' (y : LinearMap.range V) : V (A y) = (y : H) :=
      congrArg Subtype.val (LinearMap.congr_fun hA y)
    have hb (y : LinearMap.range V) : ‖p.comp A y‖ ≤ c * ‖y‖ := by
      have hh := hbound (A y)
      rw [hA'] at hh
      exact hh
    let f := (p.comp A).mkContinuous c hb
    obtain ⟨g,hg,hn⟩ := Real.exists_extension_norm_eq (LinearMap.range V) f
    refine ⟨(InnerProductSpace.toDual ℝ H).symm g, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map, hn]
      exact (p.comp A).mkContinuous_norm_le hc hb
    · intro x
      rw [InnerProductSpace.toDual_symm_apply]
      exact (hg (V.rangeRestrict x)).trans (hp (A (V.rangeRestrict x)) x (hA' _))
  · rintro ⟨u,hu,hp⟩ x
    have h := (abs_real_inner_le_norm u (V x)).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    rw [hp] at h
    rw [← mul_pow, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr h

end

end FiniteWhitney
