module
public import TriplePrice.PairMoments

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Polynomial Roots

variable {K : Type*} [Field K] [CharZero K] {w : Profile.Value K}
    {z z' ε σ : K} {p r r' s' N' h' : ℕ} [NeZero p] {c c' : ℝ}

/-- A right input using the actual unperturbed normalized powers. -/
def right (p : ℕ) [NeZero p] (r r' : ℕ) (z z' ε σ : K)
    (N' l' h' j' a' t' : ℕ) :=
  pair p (longInput p r' z' σ N' l' h') (shortInput (tau p r z ε) j')
    (z'^a') ((phase p r z)^t')

theorem right_bound (hp : p.Prime) (hw : w.v p = 1)
    (hz : IsPrimitiveRoot z (p^(r+2))) (hz' : IsPrimitiveRoot z' (p^(r'+s'+1)))
    (he' : 0 < r'+s') (hε : ε ≠ 0) (he : w.v ε = c) (hc : 0 < c) (hca : c < A p)
    (hσ : σ ≠ 0) (hs : w.v σ = c') (hc' : 0 < c')
    (hl : r' = 0 ∨ A p / (p:ℝ)^(s'+1) ≤ c') (hu : c' ≤ A p / (p:ℝ)^s')
    (hN : N' < p^r') (hh : h' < p^s') (l' j' a' t' l j : ℕ) :
    let θ := coefficients (Fin p × Fin p) K (phase p r z)
    let F := right p r r' z z' ε σ N' l' h' j' a' t'
    (scalarLevel w).ok (F (qfall θ Prod.fst l*qfall θ Prod.snd j)) (-(l*c'+j*(A p-c))) := by
  have hξ := primitive_phase hp hz
  have h₁ := long_bound hp hw hz' he' hξ hσ hs hc'.le hl hu hN l' hh a'
  obtain ⟨_,_,hτ,hv⟩ := scalar_pair hp hw hz hε he hε he
  have h₂ := short_bound hp hw hξ hτ hv (by linarith) (by linarith) j' t'
  exact pair_bound hξ.pow_eq_one (hξ.ne_one hp.one_lt) h₁ h₂ l j

end TriplePrice.Charged.Moments
