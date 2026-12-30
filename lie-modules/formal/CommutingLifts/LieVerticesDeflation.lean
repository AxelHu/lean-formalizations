module
public import CommutingLifts.LieVerticesAugmentation

/-!
# Passage from the kernel of a character to its quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Norms

variable {G R M L : Type} [Group G] [Fintype G] [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]
    (P : Subgroup G) [P.Normal] (ρ : Representation R G M)
    (σ : Representation R (G ⧸ P) L) (χ : (G ⧸ P) →* Rˣ)

/-- A model of the normal subgroup invariants in which the ordinary
subgroup norm is known to be onto. -/
structure Model where
  inc : L →ₗ[R] M
  inj : Function.Injective inc
  acts : ∀ (g : G) (x : L), ρ g (inc x) = inc (σ (QuotientGroup.mk g) x)
  fixed_range : LinearMap.range inc = fixed (sub ρ P)
  onto : fixed (sub ρ P) ≤ LinearMap.range (sub ρ P).norm

namespace Model
variable {P ρ σ} (D : Model P ρ σ)

abbrev up := twist ρ (χ.comp (QuotientGroup.mk' P))

theorem compat (g : G) (v : L) :
    up (ρ := ρ) χ g (D.inc v) = D.inc (twist σ χ (QuotientGroup.mk g) v) := by
  change (↑((χ (QuotientGroup.mk g))⁻¹) : R) • ρ g (D.inc v) =
    D.inc ((↑((χ (QuotientGroup.mk g))⁻¹) : R) • σ (QuotientGroup.mk g) v)
  rw [D.acts, map_smul]

omit [Fintype G] in
theorem restrict :
    sub (up (ρ := ρ) χ) P = sub ρ P := by
  ext g x
  have h : (g.val : G ⧸ P) = 1 := QuotientGroup.eq_one_iff g.val |>.mpr g.property
  simp [sub, up, twist, h]

theorem fixed_iff (v : L) :
    D.inc v ∈ fixed (up (ρ := ρ) χ) ↔ v ∈ fixed (twist σ χ) := by
  constructor
  · intro h q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    apply D.inj
    rw [← compat]
    exact h g
  · intro h g
    rw [compat, h _]

def equivalence :
    fixed (twist σ χ) ≃ₗ[R] fixed (up (ρ := ρ) χ) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict _ (D.inc.comp (fixed (twist σ χ)).subtype)
      (fun x => (fixed_iff χ D x.val).mpr x.property)) (by
    constructor
    · intro x y he
      exact Subtype.ext (D.inj (congrArg Subtype.val he))
    · intro y
      have hy : y.val ∈ LinearMap.range D.inc := by
        rw [D.fixed_range, ← restrict χ]
        exact fun g => y.property g.val
      obtain ⟨v,hv⟩ := hy
      refine ⟨⟨v,(fixed_iff χ D v).mp ?_⟩, Subtype.ext hv⟩
      rw [hv]
      exact y.property)

theorem norm_value {x : M} {v : L} (hx : (sub ρ P).norm x = D.inc v) :
    (up (ρ := ρ) χ).norm x = D.inc ((twist σ χ).norm v) := by
  rw [norm_cosets _ P, restrict, hx, norm_apply, map_sum]
  apply sum_congr rfl
  intro q _
  rw [compat, rep_mk]

theorem norm_map :
    (image (twist σ χ)).map (equivalence χ D).toLinearMap =
      image (up (ρ := ρ) χ) := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨v,hv⟩ : ∃ v, (twist σ χ).norm v = y.val := hy
    have hm : D.inc v ∈ fixed (sub ρ P) := by rw [← D.fixed_range]; exact ⟨v,rfl⟩
    obtain ⟨x,hx⟩ := D.onto hm
    refine ⟨x, ?_⟩
    change (up (ρ := ρ) χ).norm x = D.inc y.val
    rw [norm_value χ D hx, hv]
  · intro y hy
    obtain ⟨x,hx⟩ : ∃ x, (up (ρ := ρ) χ).norm x = y.val := hy
    have hm : (sub ρ P).norm x ∈ LinearMap.range D.inc := by
      rw [D.fixed_range]
      exact fun g => Representation.self_norm_apply _ g _
    obtain ⟨v,hv⟩ := hm
    refine ⟨⟨(twist σ χ).norm v, fun g => Representation.self_norm_apply _ g v⟩,
      ⟨v,rfl⟩, ?_⟩
    apply Subtype.ext
    exact (norm_value χ D hv.symm).symm.trans hx

def quotient : Tate (twist σ χ) ≃ₗ[R] Tate (up (ρ := ρ) χ) :=
  Submodule.Quotient.equiv _ _ (equivalence χ D) (norm_map χ D)

end Model

/-- If the kernel invariants are copies of an augmentation lattice, the
entire weighted obstruction is given by a single scalar. -/
def quotient_augmentation (D : Model P ρ (regularAug (G ⧸ P) R L))
    {d : R} {t : G ⧸ P} (he : d = 1 - (↑((χ t)⁻¹) : R))
    (hd : ∀ g, d ∣ 1 - (↑((χ g)⁻¹) : R)) (hr : IsSMulRegular L d) :
    Tate (twist ρ (χ.comp (QuotientGroup.mk' P))) ≃ₗ[R]
      (L ⧸ LinearMap.range (d • (LinearMap.id : L →ₗ[R] L))) :=
  (Model.quotient χ D).symm.trans (augTate L χ he hd hr)

end Norms

end LieVertices

end
end CommutingLifts
