module
public import TriplePrice.RootScalars
public import TriplePrice.ChargeMargin

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Roots
open Finset

variable {K R : Type*} [Field K] [CommRing R] {w : Profile.Value K}
    {p r : ℕ} {z ε σ : K} {c c' : ℝ} {H : Level R} {φ : K →+* R}

def alpha (p r : ℕ) (z : K) (c : ℝ) (ε : K) :=
  if c ≤ B p then ε else z^(p^r)-1

def tau (p r : ℕ) (z σ : K) := (phase p r z-1) * σ⁻¹

theorem compatible (hσ : σ ≠ 0) : tau p r z σ * σ = phase p r z-1 := by
  rw [tau,mul_assoc,inv_mul_cancel₀ hσ,mul_one]

variable [CharZero K]

theorem scalar_pair (hp : p.Prime) (hw : w.v p = 1) (hz : IsPrimitiveRoot z (p^(r+2)))
    (hε : ε ≠ 0) (he : w.v ε = c) (hσ : σ ≠ 0) (hs : w.v σ = c') :
    alpha p r z c ε ≠ 0 ∧ w.v (alpha p r z c ε) = m p c ∧
    tau p r z σ ≠ 0 ∧ w.v (tau p r z σ) = A p-c' := by
  obtain ⟨hu,h₁⟩ := depth (s := 1) hp hw hz
  have hn := sub_ne_zero.mpr (hu.ne_one (one_lt_pow₀ hp.one_lt (by omega)))
  obtain ⟨h₀,h₂⟩ := phase_value hp hw hz
  have hd : w.v (tau p r z σ) = A p-c' := by
    rw [tau,w.mul h₀ (inv_ne_zero hσ), inverse w hσ, hs, h₂, sub_eq_add_neg]
  refine ⟨?_,?_,mul_ne_zero h₀ (inv_ne_zero hσ),hd⟩
  · unfold alpha
    split
    · exact hε
    exact hn
  unfold alpha m
  by_cases h : c ≤ B p
  · rw [ite_eq_left h, min_eq_left h, he]
  rw [ite_eq_right h,min_eq_right (le_of_not_ge h),h₁,pow_one,B]

theorem charges (h : Respects w H φ) (hp : p.Prime) (hw : w.v p = 1)
    (hz : IsPrimitiveRoot z (p^(r+2))) (hε : ε ≠ 0) (he : w.v ε = c)
    (hσ : σ ≠ 0) (hs : w.v σ = c') :
    H.ok (φ (alpha p r z c ε)⁻¹) (-m p c) ∧
    H.ok (φ (tau p r z σ)⁻¹) (-(A p-c')) ∧ H.ok (φ σ⁻¹) (-c') := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := scalar_pair hp hw hz hε he hσ hs
  exact ⟨normalizer h h₁ h₂, normalizer h h₃ h₄, normalizer h hσ hs⟩

end TriplePrice.Charged.Roots
