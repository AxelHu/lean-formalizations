module

public import CommutingLifts.LieVerticesSmithPermutation

/-!
# Coset sums in the regular lattice

The value of the regular family at the identity coset identifies
functions on G/H with H-fixed vectors. Its coefficients involve
inversion because these functions carry the right action.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Norms Signs

variable {G : Type} [Group G] [Fintype G] (H : Subgroup G)

abbrev orbitRead := readAt G ((1 : G) : G ⧸ H)

theorem orbit_coeff (v : G ⧸ H → ℤ) (g : G) :
    (orbitRead H v).coeff g = v (g⁻¹ : G) := by
  rw [orbitRead,read_coeff]
  change v ((g⁻¹ * 1 : G) : G ⧸ H) = _
  rw [mul_one]

theorem orbit_injective : Function.Injective (orbitRead H) := by
  intro v w h
  funext q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  have he := congrArg (fun x : A ℤ G => x.coeff g⁻¹) h
  simpa only [orbit_coeff,inv_inv] using he

theorem orbit_onto {y : A ℤ G} (hy : y ∈ fixed (sub (regular ℤ G) H)) :
    ∃ v, orbitRead H v = y := by
  refine ⟨fun q => y.coeff (rep q)⁻¹,?_⟩
  apply MonoidAlgebra.ext
  ext g
  rw [orbit_coeff]
  have hf := congrArg (fun z : A ℤ G => z.coeff g) (hy ⟨_,difference (P := H) g⁻¹⟩)
  change (regular ℤ G ((g⁻¹)⁻¹ * rep ((g⁻¹ : G) : G ⧸ H)) y).coeff g = y.coeff g at hf
  rw [regular_coeff,inv_inv,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] at hf
  exact hf

theorem orbit_norm (v : G ⧸ H → ℤ) :
    orbitRead H v ∈ LinearMap.range (sub (regular ℤ G) H).norm := by
  let y : A ℤ G := ∑ q, single (rep q)⁻¹ (v q)
  refine ⟨y,?_⟩
  have hs (z : A ℤ G) : ∑ g, single g (z.coeff g) = z := by
    rw [← Finsupp.sum_fintype _ _ (fun g => single_zero g),sum_coeff_single]
  conv_rhs => rw [← hs (orbitRead H v)]
  rw [norm_apply,← Equiv.sum_comp (Equiv.inv G),sum_cosets H]
  unfold y
  simp only [map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← Equiv.sum_comp (Equiv.inv H)]
  apply sum_congr rfl
  intro u _
  change regular ℤ G u.val⁻¹ (single (rep q)⁻¹ (v q)) =
    single (rep q * u.val)⁻¹ ((orbitRead H v).coeff (rep q * u.val)⁻¹)
  have hq : QuotientGroup.mk (rep q * u.val) = q := by
    rw [← rep_mk q]
    apply QuotientGroup.eq.mpr
    simp
  rw [orbit_coeff,inv_inv,hq,regular_apply,of_apply,single_mul_single,one_mul,mul_inv_rev]

theorem regular_covered : Covered (regular ℤ G) := by
  intro H x hx
  obtain ⟨v,rfl⟩ := orbit_onto H hx
  exact orbit_norm H v

end
end CommutingLifts.LieVertices.Smith
