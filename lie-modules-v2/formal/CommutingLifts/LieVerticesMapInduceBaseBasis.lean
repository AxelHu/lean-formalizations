module

public import CommutingLifts.LieVerticesMapInduceBaseInvert

/-!
# Testing base change on a basis and recognizing units at a local prime
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- A common basis realizes the scalar extension, even over rings that are not domains. -/
theorem base_of_basis {A C ι : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup C] [Module R C] [Module S C] [IsScalarTower R S C]
    {f : A →ₗ[R] C} (b : Basis ι R A) (c : Basis ι S C) (h : ∀ i, f (b i) = c i) :
    IsBaseChange S f := by
  let e := (b.baseChange S).equiv c (Equiv.refl ι)
  refine IsBaseChange.of_equiv e ?_
  have he : (e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R S A 1) = f := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.restrictScalars_apply,LinearEquiv.coe_toLinearMap,
      TensorProduct.mk_apply,← Basis.baseChange_apply S b i]
    exact ((b.baseChange S).equiv_apply i c (Equiv.refl ι)).trans (h i).symm
  exact LinearMap.congr_fun he

theorem field_base {A C K : Type} [Field K] [AddCommGroup A] [Free ℤ A] [Module.Finite ℤ A]
    [AddCommGroup C] [Module K C] {f : A →ₗ[ℤ] C} (h : Smith.Extension K f) :
    IsBaseChange K f := by
  let b := Free.chooseBasis ℤ A
  exact base_of_basis b (MapLift.basis h b) (fun i => (MapLift.basis_apply h b i).symm)

/-- In any local ring in which `p` is a nonunit, every integer prime to `p` becomes a unit. -/
theorem unit_away [IsLocalRing S] {p : ℕ} [Fact p.Prime] (hp : ¬ IsUnit (p : S))
    (k : ℤ) (hk : ¬(p : ℤ) ∣ k) : IsUnit (algebraMap ℤ S k) := by
  have h := ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).coprime_iff_not_dvd).mpr hk
  obtain ⟨u,v,he⟩ := h.map (algebraMap ℤ S)
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one he with hu | hv
  · exact (hp (by simpa only [map_natCast] using isUnit_of_mul_isUnit_right hu)).elim
  exact isUnit_of_mul_isUnit_right hv

end
end CommutingLifts.LieVertices.MapInduce
