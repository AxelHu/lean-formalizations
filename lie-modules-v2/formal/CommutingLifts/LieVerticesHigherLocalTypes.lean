module

public import CommutingLifts.LieVerticesHigherAuxiliary

/-!
# Elementary factors for every bounded-order character twist
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B A : Type} [CommRing R] [CommGroup G] [CommGroup B] [Fintype B]
    [AddCommGroup A] [Module R A]

namespace Series

theorem plain_factors {a p : ℕ} {q : R} {ρ : Rep R G A} (l : Plain ρ p (a+1) q)
    (u : R) (n : ℕ) : HasFactors (p : R) u (GroupH ρ (n+1)) := by
  have he := read_positive l.g n
  rw [(plain_series l).2,map_zero] at he
  have hz : l.g n = 0 := by exact_mod_cast he.symm
  let e := l.profile.positive n
  refine ⟨l.f n,0,⟨e.trans (LinearEquiv.prodCongr (LinearEquiv.refl _ _) ?_)⟩⟩
  rw [hz]
  exact LinearEquiv.ofSubsingleton _ _

end Series

namespace Ladder

variable {a : ℕ} {ρ : Rep R G A} (d : Ladder R B ρ a)

open Character

variable [IsDomain R] [IsPrincipalIdealRing R] (s : B)
    (hs : Generates s) (hr : (Fintype.card B : R) ≠ 0)
    (hp : (Fintype.card B).Prime) (m : ℕ)
    (χ : G →* Rˣ) (hm : ∀ x, (χ x)^m = 1)

omit [IsDomain R] [IsPrincipalIdealRing R] in
include d hp hm in
theorem divides_order (hn : χ ≠ 1) : Fintype.card B ∣ m := by
  obtain ⟨x,hx⟩ : ∃ x, χ x ≠ 1 := by
    by_contra! h
    exact hn (MonoidHom.ext h)
  have he := order_prime hp (χ x) hx (by rw [← map_pow,d.exponent,map_one])
  exact he ▸ orderOf_dvd_of_pow_eq_one (hm x)

include d hs hr hp hm in
theorem factors (n : ℕ) :
    HasFactors (Fintype.card B : R) (extra R s m) (GroupH (twistBy ρ χ) (n+1)) := by
  by_cases h : χ = 1
  · rw [h,twist_trivial]
    exact Series.plain_factors (d.plain s hs hr) _ n
  obtain ⟨ζ,hζ,_⟩ := d.characterTower hp s hs χ h
  have h₂ : hasSecond R s m := ⟨d.divides_order hp m χ hm h,ζ,hζ⟩
  rw [extra,dite_eq_left h₂]
  let l := d.twist s hs hr hp h₂.2.choose h₂.2.choose_spec χ h
  exact ⟨l.f n,l.g n,⟨l.profile.positive n⟩⟩

end Ladder

end
end CommutingLifts.LieVertices.Higher
