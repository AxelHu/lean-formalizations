module
public import TriplePrice.ReadBinary
public import TriplePrice.OptimalBands

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Roots
open Finset

variable {K : Type*} [Field K] [CharZero K]
    {w : Profile.Value K} {z ε σ : K} {r e' k N : ℕ} {β c c' a b : ℝ}

def bitAbove (w : Profile.Value K) (c : ℝ) (f : Bool → K) (t : ℝ) :=
  (scalarLevel w).ok (f false) t ∧ (scalarLevel w).ok (f true - f false) (t+(1-c))

/-- The actual dyadic estimates, with all normalizers and both coefficient
differences. Only the first column can have a nonzero error on reduction. -/
theorem binary_prime (he : 4 ≤ r+2) (he' : 4 ≤ e')
    (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) (hβ : 0 < β)
    (hl : Bands.Best 2 (r+2) 1 β a b c) (hr : Bands.Best 2 e' 1 β b a c')
    (hc : 1/4 < c) (hw : w.v 2 = 1) (hz : IsPrimitiveRoot z (2^(r+2)))
    (hε : ε ≠ 0) (hec : w.v ε = c) (hσ : σ ≠ 0) (hsc : w.v σ = c')
    (hk : k < 2^r) (hN : N < 2^r) (s t t' l i : ℕ) :
    let φ := coefficients Bool K
    let g := 2^r
    let η := (φ z)^g
    let Q := η^s * signBit r z
    let V := bitVector (φ z) g N l i (φ ∘ recip z) (φ ∘ recip (z^2)) c
      (φ (newton z N (z^N))⁻¹) (φ (alpha 2 r z c ε)⁻¹) (φ (scale 2 r z c ε))
      (φ (phase 2 r z-1)⁻¹)
    let T := V ((φ z)^k*Q) 1
    let Z := fun d => (η^2)^(t+bitVal d)
    let R₀ := fun d => V ((φ z)^k*(Q*η^(t+bitVal d))) (Z d)
    let S := fun d => (1-Z d)*φ (tau 2 r z σ)⁻¹
    let M := fun d => η^(t'*bitVal d)
    let E := fun d => R₀ d*M d - T
    let F := fun d => R₀ d*M d*S d - T*S d
    let δ := bitGain c
    let ok := bitAbove w c
    0 < c' ∧ c' ≤ δ ∧
    (δ = c' → c' = 1/4 ∧ (1-c')*b ≤ (1-c)*a) ∧
    ok (E false) δ ∧ ok ((E true-E false)*φ σ⁻¹) (δ-c') ∧
    ok (F false) (δ+c') ∧ ok ((F true-F false)*φ σ⁻¹) δ ∧
    ok (((E true-E false)-(R₀ true-R₀ false))*φ σ⁻¹) (1/2-c') := by
  have hp := Nat.prime_two
  have h := Bands.crossed hp.two_le (by omega) (by omega) ha hb hβ hl hr
  have ht : 0 ≤ 1-c := by linarith [binary_levels.1,h.lt]
  have hw' : w.v (↑(2:ℕ)) = 1 := by simpa using hw
  have hG : Respects w (readBit w (1-c) ht) (coefficients Bool K) := read_constants w ht
  obtain ⟨h₀,h₁,_,hv,hμ,D,hD,hd,hρ⟩ := push hG hp hw' (by omega) hz hk hN hε hec
  obtain ⟨hα,hτ,hσ'⟩ := charges hG hp hw' hz hε hec hσ hsc
  obtain ⟨hA,hB,hC⟩ := binary_levels
  simp only [m,hA,hB,hC,Nat.cast_ofNat,show (2:ℝ)-1 = 1 by norm_num,one_mul]
    at h₀ h₁ hμ hD hα hτ
  exact bit_row _ he he' h hab hk h₀ h₁ (sign_charge hw hz ht) (sign_square hz) hc
    s t t' l i hv D hD.le hd hρ hα hμ _ _ hτ hσ'

end TriplePrice.Charged.Roots
