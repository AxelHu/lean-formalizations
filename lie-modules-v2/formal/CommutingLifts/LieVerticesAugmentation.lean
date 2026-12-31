module
public import CommutingLifts.LieVerticesShapiro

/-!
# Elementary divisors of the twisted norm on an augmentation lattice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Norms

variable (G R M : Type) [Group G] [Fintype G] [CommRing R]
    [AddCommGroup M] [Module R M]

/-- Augmentation kernel with multiplicity module M. -/
def aug : Submodule R (G → M) where
  carrier := {x | ∑ g, x g = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ∑ g, (a g + b g) = 0
    rw [sum_add_distrib, ha, hb, zero_add]
  smul_mem' := by
    intro r x hx
    change ∑ g, r • x g = 0
    rw [← smul_sum, hx, smul_zero]

def regularAug : Representation R G (aug G R M) where
  toFun g := {
    toFun := fun x => ⟨fun t => x.val (t*g), by
      exact (Equiv.sum_comp (Equiv.mulRight g) x.val).trans x.property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f t
    exact congrArg f.val (mul_one t)
  map_mul' g h := by
    ext f t
    exact congrArg f.val (mul_assoc t g h).symm

variable {G R} (χ : G →* Rˣ)

abbrev weightedAug := twist (regularAug G R M) χ

def first : aug G R M →ₗ[R] M where
  toFun x := x.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem first_value {x : aug G R M} (hx : x ∈ fixed (weightedAug M χ)) (g : G) :
    x.val g = (χ g : R) • first M x := by
  have h := (fixed_twist _ χ _).mp hx g
  have e : x.val (1*g) = (χ g : R) • first M x := congrArg (first M) h
  rwa [one_mul] at e

theorem first_norm (x : aug G R M) :
    first M ((weightedAug M χ).norm x) = ∑ g, (↑((χ g)⁻¹) : R) • x.val g := by
  rw [norm_apply, map_sum]
  apply sum_congr rfl
  intro g _
  change (↑((χ g)⁻¹) : R) • x.val (1*g) = _
  rw [one_mul]

def differenceAt (t : G) (m : M) : aug G R M :=
  ⟨fun g => (if g = 1 then m else 0) - if g = t then m else 0, by
    change (∑ g : G, ((if g = 1 then m else 0) - if g = t then m else 0)) = 0
    simp [sum_sub_distrib]⟩

theorem norm_difference (t : G) (m : M) :
    first M ((weightedAug M χ).norm (differenceAt M t m)) =
      (1 - (↑((χ t)⁻¹) : R)) • m := by
  rw [first_norm]
  simp [differenceAt, smul_sub, smul_ite, sum_sub_distrib, sub_smul]

theorem first_image {d : R} (hd : ∀ g, d ∣ 1 - (↑((χ g)⁻¹) : R))
    (x : aug G R M) : ∃ m : M, first M ((weightedAug M χ).norm x) = d • m := by
  choose b hb using hd
  refine ⟨-∑ g, b g • x.val g, ?_⟩
  rw [first_norm, smul_neg, smul_sum]
  calc
    _ = (∑ g, x.val g) - ∑ g, b g • d • x.val g := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro g _
      rw [smul_comm (b g) d, smul_smul, ← hb, sub_smul, one_smul, sub_sub_cancel]
    _ = _ := by
      rw [show ∑ g, x.val g = 0 from x.property, zero_sub]
      congr 1
      exact sum_congr rfl (fun g _ => smul_comm _ _ _)

theorem char_zero_sum {d : R} {t : G} (he : d = 1 - (↑((χ t)⁻¹) : R))
    (hr : IsSMulRegular M d) (v : M) : ∑ g, (χ g : R) • v = 0 := by
  apply hr
  change d • ∑ g, (χ g : R) • v = d • (0 : M)
  rw [he, sub_smul, one_smul, smul_zero, sub_eq_zero, smul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft t⁻¹)
  intro g
  change _ = (χ (t⁻¹*g) : R) • v
  rw [smul_smul, map_mul, map_inv, Units.val_mul]

def augFixed {d : R} {t : G} (he : d = 1 - (↑((χ t)⁻¹) : R))
    (hr : IsSMulRegular M d) : fixed (weightedAug M χ) ≃ₗ[R] M where
  toFun x := first M x.val
  invFun m := ⟨⟨fun g => (χ g : R) • m, char_zero_sum M χ he hr m⟩, by
    apply (fixed_twist _ χ _).mpr
    intro g
    apply Subtype.ext
    funext a
    change (χ (a*g) : R) • m = (χ g : R) • (χ a : R) • m
    rw [map_mul, Units.val_mul, mul_smul, smul_comm]⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact (first_value M χ x.property g).symm
  right_inv m := by
    change (χ 1 : R) • m = m
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exactly one scalar, with its full valuation, per copy of the augmentation
ideal. The coefficient ring need not be a valuation ring. -/
theorem aug_image {d : R} {t : G} (he : d = 1 - (↑((χ t)⁻¹) : R))
    (hd : ∀ g, d ∣ 1 - (↑((χ g)⁻¹) : R)) (hr : IsSMulRegular M d) :
    (image (weightedAug M χ)).map (augFixed M χ he hr).toLinearMap =
    LinearMap.range (d • (LinearMap.id : M →ₗ[R] M)) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,hv⟩ : ∃ v, (weightedAug M χ).norm v = x.val := hx
    obtain ⟨m,hm⟩ := first_image M χ hd v
    refine ⟨m, ?_⟩
    change d • m = first M x.val
    rw [← hv, hm]
  · rintro _ ⟨m,rfl⟩
    let v : aug G R M := differenceAt M t m
    refine ⟨⟨(weightedAug M χ).norm v, fun g => Representation.self_norm_apply _ g v⟩,
      ⟨v,rfl⟩, ?_⟩
    change first M ((weightedAug M χ).norm (differenceAt M t m)) = d • m
    rw [norm_difference, he]

def augTate {d : R} {t : G} (he : d = 1 - (↑((χ t)⁻¹) : R))
    (hd : ∀ g, d ∣ 1 - (↑((χ g)⁻¹) : R)) (hr : IsSMulRegular M d) :
    Tate (weightedAug M χ) ≃ₗ[R] (M ⧸ LinearMap.range (d • (LinearMap.id : M →ₗ[R] M))) :=
  Submodule.Quotient.equiv _ _ (augFixed M χ he hr) (aug_image M χ he hd hr)

end Norms

end LieVertices

end
end CommutingLifts
