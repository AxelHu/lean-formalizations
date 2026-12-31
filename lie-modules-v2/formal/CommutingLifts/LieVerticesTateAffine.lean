module
public import CommutingLifts.LieVerticesTateCyclic
public import CommutingLifts.LieVerticesAffChar

/-!
# A single possible local factor for the Tate module of every affine summand.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Norms Higher
namespace TransferZero

variable {R G : Type} [CommRing R] [IsDomain R] [CharZero R] [Group G] [Fintype G]
    {p m : ℕ} [Fact p.Prime] {q : R}

/-- If p divides the exponent, use any primitive root. Otherwise the
weighted Tate module vanishes, and this condition is vacuous. -/
def Factor (p m : ℕ) (q : R) : Prop :=
  p ∣ m → ∃ ζ : R, IsPrimitiveRoot ζ p ∧ q = 1 - ζ

theorem ordinary (h : Source.Elementary G p) :
    fixed (h.translation R) ≤ (h.translation R).norm.range := by
  let := h.abelian
  let := h.vector
  let χ : G →* Rˣ := 1
  intro x hx
  have hi : x ∈ AffChar.byKernel (h.translation R) χ := fun g => hx g.val
  have hm : x ∈ (sub (h.translation R) χ.ker).norm.range :=
    (AffChar.kernel_range (p := p) h.action (AffChar.elementary_regular h) χ).le hi
  obtain ⟨y,hy⟩ := hm
  let e : χ.ker ≃ G := ⟨Subtype.val,fun g => ⟨g,rfl⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨y,Eq.trans ?_ hy⟩
  rw [norm_apply,norm_apply]
  exact (Equiv.sum_comp e (fun g => h.translation R g y)).symm

theorem affine (hq : Factor p m q) (h : Source.Elementary G p)
    (χ : G →* Rˣ) (hc : ∀ g, (χ g)^m = 1) :
    HasFactors q q (Tate (twist (h.translation R) χ)) := by
  by_cases ht : χ = 1
  · rw [ht,untwisted]
    exact none (ordinary h)
  obtain ⟨g,hg⟩ := not_forall.mp (show ¬ ∀ g, χ g = 1 from fun e => ht (MonoidHom.ext e))
  have hm := (AffChar.primitive h χ g hg).dvd_of_pow_eq_one m
    (show (χ g : R)^m = 1 by rw [← Units.val_pow_eq_pow_val,hc,Units.val_one])
  obtain ⟨ζ,hζ,rfl⟩ := hq hm
  let _ := AffChar.eigen_free h χ g hg
  let _ := AffChar.eigen_finite h χ g hg
  exact uniform (AffChar.norm_range_root h χ ht ζ hζ)

end TransferZero

end LieVertices

end
end CommutingLifts
