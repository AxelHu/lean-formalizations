module
public import TriplePrice.RootCharges
public import TriplePrice.GridEvaluation

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Roots
open Finset

variable {K R I : Type*} [Field K] [CommRing R] {w : Profile.Value K}
    {p r k N : ℕ} {z ε : K} {c : ℝ} {H : Level R} {φ : K →+* R}

/-- A scalar enters the same filtered ring as the digit functions. -/
def Respects (w : Profile.Value K) (H : Level R) (φ : K →+* R) :=
  ∀ {a t}, (scalarLevel w).ok a t → H.ok (φ a) t

def coefficients (I K : Type*) [Field K] : K →+* (I → K) where
  toFun a := fun _ => a
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem to_grid (w : Profile.Value K) (X U : I → Fin p) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Respects w (grid (scalarLevel w) X U r s hr hs) (coefficients I K) :=
  fun {_ _} h => Expansion.constant h

theorem lift_block (h : Respects w H φ) {g : ℕ} {u : ℕ → K} {b d : ℝ}
    (hz : BlockRoots (scalarLevel w) z g u b d) :
    BlockRoots H (φ z) g (φ ∘ u) b d := by
  refine ⟨h hz.base, ?_, ?_⟩
  · simpa only [map_sub,map_one,map_pow] using h hz.level
  intro i hi hi'
  obtain ⟨hm,hv⟩ := hz.factors i hi hi'
  refine ⟨?_, h hv⟩
  simpa only [map_mul,map_one,map_sub,map_pow,Function.comp_apply] using congrArg φ hm

theorem normalizer (h : Respects w H φ) (hn : ε ≠ 0) (he : w.v ε = c) :
    H.ok (φ ε⁻¹) (-c) := by
  apply h
  intro _
  rw [inverse w hn, he]

variable [CharZero K]

theorem push (h : Respects w H φ) (hp : p.Prime) (hw : w.v p = 1)
    (hr : 0 < r) (hz : IsPrimitiveRoot z (p^(r+2)))
    (hk : k < p^r) (hN : N < p^r) (hε : ε ≠ 0) (hc : w.v ε = c) :
    let g := p^r
    let ξ := ((φ z)^g)^p
    BlockRoots H (φ z) g (φ ∘ recip z) (B p) (C p) ∧
    BlockRoots H ((φ z)^p) g (φ ∘ recip (z^p)) (A p) (B p) ∧
    ξ^p = 1 ∧ φ (phase p r z-1)⁻¹ * (ξ-1) = 1 ∧
    H.ok (φ (scale p r z c ε))
      (if c ≤ B p then -A p else -(((p:ℝ)-1)*B p + c)) ∧
    ∃ L : Layers (Fin r), L.cap = C p ∧
      (∀ i < N, H.ok ((φ z)^k - (φ z)^i) (L.cost i k)) ∧
      H.ok (φ (newton z N (z^N))⁻¹) (-L.total N) := by
  intro g ξ
  obtain ⟨D,hd,hd',hρ⟩ := low hp hw hr hz hk hN
  have hv := (phase_value hp hw hz).1
  refine ⟨lift_block h (first hp hw hr hz), ?_, ?_, ?_, ?_, D, hd, ?_,h hρ⟩
  · simpa only [map_pow] using lift_block h (second hp hw hr hz)
  · simpa only [phase,map_pow,map_one] using congrArg φ (primitive_phase hp hz).pow_eq_one
  · simpa only [map_mul,map_sub,map_one,phase,map_pow] using congrArg φ (inv_mul_cancel₀ hv)
  · exact h fun _ => (scale_value hp hw hr hz hε hc).2.ge
  intro i hi
  simpa only [map_sub,map_pow] using h (hd' i hi)

end TriplePrice.Charged.Roots
