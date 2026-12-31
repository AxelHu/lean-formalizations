import CommutingLifts.LieVerticesSixteenDirect
import CommutingLifts.LieVerticesLocalUnique

/-!
The two-root construction gives a unital ring equivalence. We check
its action on the scalar classes explicitly. Multiplication by such
a class is the scalar action on the quotient of the invariant ring.
-/

namespace LieModulesV2
open CommutingLifts LieVertices Actual Dynkin Differential Module
open Actual.Involution

noncomputable section

variable {G K V Y : Type} [Group G] [Fintype G] [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] [AddCommGroup Y] [Module K Y]
    {P : Subgroup G} {z : G}

theorem transport_scalar (q : LinearMap.ker (delta K V z) →ₗ[K] Y)
    (h : TwoTrace.Pair P z) (hk : boundaries (delta K V z) = q.ker)
    (hs : Function.Surjective q) (a : K) :
    transport q h hk hs (br P (LocalBasis.scalar K P V a)) = a • 1 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := hs y
  rw [transport_on]
  exact map_smul q a x

theorem frame_linear {n m : ℕ} {E : Subgroup (Sn n)} {s : Sn n}
    (F : Word.Frame E s m) (a : K) (x : Brauer E (End K (lie K n))) :
    F.algebra K (br E (LocalBasis.scalar K E (lie K n) a) * x) =
      a • F.algebra K x := by
  rw [map_mul]
  have hs : F.algebra K (br E (LocalBasis.scalar K E (lie K n) a)) = a • 1 :=
    transport_scalar (F.extract K) F.pair F.extract_kernel F.extract_onto a
  rw [hs, smul_mul_assoc, one_mul]

/-- The concrete comparison in equation (2.3), with all compatibility laws
on one map. No hypothesis on the existence of that map is needed. -/
theorem sixteen_algebra (K : Type) [Field K] [CharP K 2] :
    ∃ f : Brauer pairs (globalEnd K) ≃+* smallEnd K,
      (∀ (g : NormGroup pairs) x, f (normalAct g x) = toWeyl pairs g • f x) ∧
      (∀ (a : K) x, f (br pairs (LocalBasis.scalar K pairs (lie K 16) a) * x) =
        a • f x) :=
  ⟨(sixteen_comparison K).iso, (sixteen_comparison K).natural, frame_linear eightPairs⟩

end
end LieModulesV2
