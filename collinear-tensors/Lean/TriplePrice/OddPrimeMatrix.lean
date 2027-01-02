module
public import TriplePrice.RightMoments

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Roots

variable {K : Type*} [Field K] [CharZero K]
    {w : Profile.Value K} {z z' ε σ : K} {p r r' s' k N N' h' : ℕ} [NeZero p]
    {β c c' a b : ℝ}

/-- The corrected odd-prime entries against the actual right inputs.
The right digit is s'+1, with period p^r'. The integer a' already
incorporates the permutation of the right character. -/
theorem odd_matrix (hp : p.Prime) (h₃ : 3 ≤ p)
    (he : p+2 ≤ r+2) (he' : p+2 ≤ r'+s'+1) (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β)
    (hl : Bands.Best p (r+2) 1 β a b c) (hr : Bands.Best p (r'+s'+1) 1 β b a c')
    (hc : B p/2 < c) (hw : w.v p = 1) (hz : IsPrimitiveRoot z (p^(r+2)))
    (hz' : IsPrimitiveRoot z' (p^(r'+s'+1)))
    (hε : ε ≠ 0) (hec : w.v ε = c) (hσ : σ ≠ 0) (hsc : w.v σ = c')
    (hl' : r' = 0 ∨ A p / (p:ℝ)^(s'+1) ≤ c') (hu' : c' ≤ A p / (p:ℝ)^s')
    (hk : k < p^r) (hN : N < p^r) (hN' : N' < p^r') (hh' : h' < p^s')
    (s t l i j t' l' j' a' : ℕ) :
    let φ := coefficients (Fin p × Fin p) K
    let g := p^r
    let η := (φ z)^g
    let ξ := η^p
    let L := η^s * charPow ξ Prod.snd
    let Z := ξ^t * charPow ξ Prod.fst
    let V := longVector (φ z) p g N l i (φ ∘ recip z) (φ ∘ recip (z^p)) c
      (φ (newton z N (z^N))⁻¹) (φ (alpha p r z c ε)⁻¹) (φ (scale p r z c ε))
      (φ (phase p r z-1)⁻¹)
    let S := ((Z-1) * φ (tau p r z σ)⁻¹)^j
    let M := charPow η Prod.fst ^ t'
    let F := right p r r' z z' ε σ N' l' h' j' a' t'
    ∃ δ : ℝ, 0 < δ ∧ (scalarLevel w).Close δ (F (V ((φ z)^k*L) 1*S))
      (F (V ((φ z)^k*update L η Prod.fst t) Z*S*M)) := by
  have h := Bands.crossed hp.two_le (by omega) (by omega) ha hb hβ hl hr
  exact odd_prime hp h₃ he he' ha hb hβ hl hr hc hw hz hε hec hσ hsc hk hN Prod.fst
    Prod.snd s t l i j t' (right p r r' z z' ε σ N' l' h' j' a' t')
    (fun l₀ j₀ _ _ => right_bound hp hw hz hz' (by omega) hε hec h.hc h.lt hσ hsc h.hc'
      hl' hu' hN' hh' l' j' a' t' l₀ j₀)

end TriplePrice.Charged.Moments
