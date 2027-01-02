module
public import TriplePrice.UnitReference

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Orbit
open Matrix Finset
open scoped Matrix

variable {A I : Type*} [Fintype I] [DecidableEq I]

variable {K : Type*} [Field K] [Fintype A] {w : Value K} {P : Matrix I I K}
    {M : A → Matrix I I K}

theorem realize (hc : (∑ a, M a).det ≠ 0)
    (hs : Stable w (fun a => (∑ i, M i)⁻¹ * M a) P) :
    Witness w M P ((∑ a, M a)*P) := by
  have hd : ((∑ a, M a)*P).det ≠ 0 := by rw [det_mul];exact mul_ne_zero hc hs.1
  have he : ((∑ a, M a)*P)⁻¹ * (∑ a, M a) * P = 1 := by
    rw [Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
  refine ⟨hs.1,hd,?_,by rw [he,det_one];exact one_ne_zero,by rw [he,det_one,w.one]⟩
  intro a
  rw [Matrix.mul_inv_rev,Matrix.mul_assoc _ _ (M a)]
  exact hs.2 a

universe l

/-- Descent of a determinant-saturating pair, uniform over all valuations.
Only the square reference sum is required to be invertible. -/
theorem unweighted (M : A → Matrix I I K) (hc : (∑ a, M a).det ≠ 0) :
    ∃ S : Finset (Matrix I I K), ∀ w : Value K, ∃ P ∈ S, P.det ≠ 0 ∧
      ∀ {E : Type l} [Field E] (v : Value E) (φ : K →+* E),
        Over w v φ → ∀ P' Q' : Matrix I I E, Witness v (fun a => (M a).map φ) P' Q' →
          Witness w M P ((∑ a, M a)*P) ∧
          ∀ x t, above w (P⁻¹ *ᵥ x) t ↔ cut w (fun a => (∑ i, M i)⁻¹ * M a) x t := by
  classical
  let C := ∑ a, M a
  let D a := C⁻¹ * M a
  obtain ⟨S,hS⟩ := descent.{l} D
  refine ⟨S.image (fun R => R⁻¹),?_⟩
  intro w
  obtain ⟨R,hr,hn,ht⟩ := hS w
  have hu := isUnit_iff_ne_zero.mpr hn
  have hn' : (R⁻¹).det ≠ 0 := left_ne_zero_of_mul (show (R⁻¹).det*R.det ≠ 0 by
    rw [det_nonsing_inv_mul_det R hu]; exact one_ne_zero)
  refine ⟨_,mem_image.mpr ⟨R,hr,rfl⟩,hn',?_⟩
  intro E _ v φ hv P' Q' he
  have hD (i) : (∑ a, (M a).map φ)*(D i).map φ = (M i).map φ := by
    have h₀ : (∑ a, (M a).map φ) = C.map φ := (map_sum φ.mapMatrix M univ).symm
    rw [h₀,← Matrix.map_mul]
    unfold D
    rw [mul_nonsing_inv_cancel_left C _ (isUnit_iff_ne_zero.mpr hc)]
  obtain ⟨hs,hx⟩ := ht v φ hv P' (he.stable _ hD)
  exact ⟨realize hc hs,by rw [nonsing_inv_nonsing_inv R hu];exact hx⟩

end TriplePrice.Profile.Orbit
