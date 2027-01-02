module
public import TriplePrice.CompatibleCharges
public import TriplePrice.OddChannel
public import TriplePrice.OptimalBands

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Roots
open Finset

variable {K I : Type*} [Field K] [CharZero K]
    {w : Profile.Value K} {z ε σ : K} {p r e' k N : ℕ} {β c c' a b : ℝ}

/-- Corrected row at an actual odd prime. Apart from the unperturbed
right moments, the only arithmetic data are the absolute valuation,
a primitive root and two scalars of the minimizing charges. -/
theorem odd_prime (hp : p.Prime) (h₃ : 3 ≤ p)
    (he : p+2 ≤ r+2) (he' : p+2 ≤ e') (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β)
    (hl : Bands.Best p (r+2) 1 β a b c) (hr : Bands.Best p e' 1 β b a c')
    (hc : B p/2 < c) (hw : w.v p = 1) (hz : IsPrimitiveRoot z (p^(r+2)))
    (hε : ε ≠ 0) (hec : w.v ε = c) (hσ : σ ≠ 0) (hsc : w.v σ = c')
    (hk : k < p^r) (hN : N < p^r) (X U : I → Fin p) (s t l i j t' : ℕ)
    (F : (I → K) →ₗ[K] K)
    (hF : ∀ l j : ℕ, l < p → j < p →
      let ξ := coefficients I K (phase p r z)
      (scalarLevel w).ok (F (qfall ξ X l*qfall ξ U j)) (-(l*c'+j*(A p-c)))) :
    let φ := coefficients I K
    let g := p^r
    let η := (φ z)^g
    let ξ := η^p
    let L := η^s * charPow ξ U
    let Z := ξ^t * charPow ξ X
    let V := longVector (φ z) p g N l i (φ ∘ recip z) (φ ∘ recip (z^p)) c
      (φ (newton z N (z^N))⁻¹) (φ (alpha p r z c ε)⁻¹) (φ (scale p r z c ε))
      (φ (phase p r z-1)⁻¹)
    let S := ((Z-1) * φ (tau p r z σ)⁻¹)^j
    let M := charPow η X ^ t'
    ∃ δ : ℝ, 0 < δ ∧ (scalarLevel w).Close δ (F (V ((φ z)^k*L) 1*S))
      (F (V ((φ z)^k*update L η X t) Z*S*M)) := by
  have h := Bands.crossed hp.two_le (by omega) (by omega) ha hb hβ hl hr
  have hG : Respects w
      (grid (scalarLevel w) X U c' (A p-c) h.hc'.le (sub_nonneg.mpr h.lt.le))
      (coefficients I K) := to_grid w X U _ _
  obtain ⟨h₀,h₁,h₂,hv,hμ,D,hD,hd,hρ⟩ := push hG hp hw (by omega) hz hk hN hε hec
  obtain ⟨hα,hτ,_⟩ := charges hG hp hw hz hε hec hσ hsc
  have hg : Odd (p^r) := (hp.odd_of_ne_two (by omega)).pow
  refine odd_channel _ h₃ he he' h hc w X U s t rfl (small_inverse w hp hw) hk
    ⟨hg,h₀.base,h₀.level,h₀.factors⟩ ⟨hg,h₁.base,h₁.level,h₁.factors⟩
    h₂ hμ hv hα D hD.le hd hρ l i j t' _ hτ F ?_
  intro l' j' hl' hj'
  simpa only [phase, map_pow] using hF l' j' hl' hj'

end TriplePrice.Charged.Roots
