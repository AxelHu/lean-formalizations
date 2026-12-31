module
public import CommutingLifts.LieVerticesOrbitRankSigned
public import CommutingLifts.LieVerticesEulerSmith

/-!
# Base change of the integral Lie ideal as a representation.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Norms MapLift Dynkin
namespace LieLattice

variable (K : Type) [Field K] {n p : ℕ}

open Submodule

theorem through (n : ℕ) (x : A ℤ (Sn n)) :
    right (element K n) (Smith.cast K _ x) = Smith.cast K _ (right (element ℤ n) x) := by
  rw [show element K n = omegaElement K n from agrees _ _ _]
  exact cast_intertwines K n x

/-- Coefficient reduction on the Lie ideal itself. -/
def lieMap (n : ℕ) : integralLie n →ₗ[ℤ] ideal (element K n) :=
  ((Smith.cast K _).comp (integralLie n).subtype).codRestrict
    ((ideal (element K n)).restrictScalars ℤ) (by
      rintro ⟨_,x,rfl⟩
      exact ⟨_,through K n x⟩)

theorem cast_right (n : ℕ) (x : A ℤ (Sn n)) :
    (right (element K n)).rangeRestrict (Smith.cast K _ x) =
      lieMap K n ((right (element ℤ n)).rangeRestrict x) :=
  Subtype.ext (through K n x)

theorem cast_extension (hn : 1 ≤ n) : Extension K (lieMap K n) where
  spans := by
    let f := (right (element K n)).rangeRestrict
    let S := span K (Set.range (lieMap K n))
    have h : (⊤ : Submodule K (A K (Sn n))) ≤ S.comap f := by
      apply (group_extension K _).spans.trans
      apply span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact subset_span (s := Set.range (lieMap K n)) ⟨_,(cast_right K n x).symm⟩
    rintro ⟨_,x,rfl⟩ _
    exact h (mem_top (x := x))
  size := by
    rw [lattice_rank hn, (TraceRank.lieIso K n).finrank_eq, Small.dimension K hn]

theorem cast_change (hn : 1 ≤ n) :
    Change (lieRep ℤ n) (lieRep K n) (lieMap K n) := by
  refine ⟨cast_extension K hn,?_⟩
  intro g x
  exact Subtype.ext (TraceRank.cast_left K g x.val).symm

theorem comp {G H U V : Type} [Group G] [Group H] [AddCommGroup U] [AddCommGroup V]
    [Module K V] {ρ : Representation ℤ G U} {τ : Representation K G V}
    {f : U →ₗ[ℤ] V} (h : Change ρ τ f) (φ : H →* G) :
    Change (ρ.comp φ) (τ.comp φ) f :=
  ⟨h.toExtension, fun g x => h.move (φ g) x⟩

end LieLattice

end LieVertices

end
end CommutingLifts
