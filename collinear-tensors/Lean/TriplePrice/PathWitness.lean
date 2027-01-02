module
public import TriplePrice.PathBlocks

/-!
# Universal witness before passing to valuations

For all positive minor sizes simultaneously, one integral contraction has
a fixed expanded minor dividing the f-th power of every corresponding minor
over every comparison algebra. The elements of that algebra may have new
residue classes or new values.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent
open MvPolynomial IsLocalRing

universe v
variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
variable {σ U A V B : Type} [Finite σ] [DecidableEq U] [DecidableEq A]
variable [Fintype V] [Fintype B] [Fintype U] [Fintype A]
variable [Nonempty V] [Nonempty B] [Nonempty U] [Nonempty A]
variable {d : ℕ}

theorem Chain.universal (p : Chain R σ U A V B d) (r : ℕ) :
    let f := width (ResidueField R) (r * (r * d))
    ∃ x : σ → Matrix (Fin f) (Fin f) R, ∀ k : Fin r,
      ∃ (u : Fin (k.val + 1) → V × B) (v : Fin (k.val + 1) → U × A),
        ∀ {S : Type v} [CommRing S] (h : R →+* S) (y : σ → S)
          (s : Fin (k.val + 1) → V × B) (t : Fin (k.val + 1) → U × A),
          h ((p.amplify x).submatrix (Prod.map u id) (Prod.map v id)).det ∣
            ((p.contract h y).submatrix s t).det ^ f := by
  obtain ⟨ρ, hρ⟩ := joint_minors p.generic d r p.degree
  refine ⟨fun i => ρ (X i), fun k => ?_⟩
  obtain ⟨u, v, a, hu, ha⟩ := hρ k
  refine ⟨u, v, ?_⟩
  intro S _ h y s t
  rw [p.realize ρ] at hu
  apply dvd_trans (map_dvd h hu)
  rw [map_pow]
  apply pow_dvd_pow_of_dvd
  have he := map_dvd (eval₂Hom h y) (ha s t)
  rw [eval₂Hom_C, RingHom.map_det_submatrix, p.specialize] at he
  exact he

end TriplePrice.Descent
