module

public import CommutingLifts.LieVerticesSmithInverse
public import CommutingLifts.LieVerticesSmithRestriction

/-!
# Duality of norm coverage over characteristic-zero PIDs

The norm has saturated image if it covers the fixed vectors.
A generalized inverse then gives a dual lift. Thus a second
hypothesis on the dual lattice is unnecessary.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Norms

variable {R G M : Type} [CommRing R] [Group G] [Fintype G] [AddCommGroup M] [Module R M]
    (ρ : Representation R G M)

theorem dual_norm (f : Dual R M) (x : M) : ρ.dual.norm f x = f (ρ.norm x) := by
  rw [norm_apply,norm_apply,LinearMap.sum_apply,map_sum]
  exact Equiv.sum_comp (Equiv.inv G) (fun g => f (ρ g x))

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R M] [Module.Finite R M]

theorem norm_inverse (h : fixed ρ ≤ ρ.norm.range) :
    ∃ B : End R M, ρ.norm * B * ρ.norm = ρ.norm := by
  have hs (x : M) (d : R) (hd : d ≠ 0) (hx : d • x ∈ ρ.norm.range) :
      (1 : R) • x ∈ ρ.norm.range := by
    rw [one_smul]
    apply h
    obtain ⟨y,hy⟩ := hx
    intro g
    apply smul_right_injective M hd
    have hg := norm_fixed ρ y g
    rw [hy,map_smul] at hg
    exact hg
  obtain ⟨B,hB⟩ := scaled_inverse (F := ρ.norm) (k := 1) (Free.chooseBasis R M) hs
  rw [one_smul] at hB
  exact ⟨B,hB⟩

variable [CharZero R]

theorem dual_surjective (h : fixed ρ ≤ ρ.norm.range) : fixed ρ.dual ≤ ρ.dual.norm.range := by
  obtain ⟨B,hB⟩ := norm_inverse ρ h
  intro f hf
  have hv (x : M) : f (ρ.norm x) = (Fintype.card G : R) * f x := by
    rw [← dual_norm,norm_apply]
    simp only [show ∀ g, ρ.dual g f = f from hf,sum_const,card_univ,
      LinearMap.smul_apply,nsmul_eq_mul]
  refine ⟨f.comp B,LinearMap.ext ?_⟩
  intro x
  rw [dual_norm,LinearMap.comp_apply]
  have hc : (Fintype.card G : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hc
  rw [← hv,← hv]
  exact congrArg f (LinearMap.congr_fun hB x)

theorem covered_dual (h : Covered ρ) : Covered ρ.dual :=
  fun P => dual_surjective (sub ρ P) (h P)

end
end CommutingLifts.LieVertices.Smith
