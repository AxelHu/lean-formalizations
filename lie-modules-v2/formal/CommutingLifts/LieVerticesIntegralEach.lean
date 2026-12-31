module
public import CommutingLifts.LieVerticesIntegralAffine
public import CommutingLifts.LieVerticesMapInduceBaseCopies

/-!
# Integral lifts on each actual stabilizer, with the prescribed residue map.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Norms MapLift Dynkin Counting Flags.Partition
open scoped Source.Elementary
namespace LieLattice

variable {n p : ℕ} [Fact p.Prime] {T : Subgroup (Sn n)} {P : Subgroup T}
    (s : Supported P (Letter n) p) (hn : 1 ≤ n)

include hn in
theorem lift_each
    (u : (elementary s).lattice (ZMod p) →ₗ[ZMod p] ideal (element (ZMod p) n))
    (hu : u ∈ hom ((elementary s).translation (ZMod p)) (sub (sub (lieRep (ZMod p) n) T) P)) :
    ∃ v : (elementary s).lattice ℤ →ₗ[ℤ] integralLie n,
      v ∈ hom ((elementary s).translation ℤ) (sub (sub (lieRep ℤ n) T) P) ∧
      ∀ x, u ((elementary s).reduceMap (ZMod p) x) = lieMap (ZMod p) n (v x) := by
  let h := elementary s
  let := h.abelian
  let := h.vector
  exact lift_affine s hn h.action h.regular (h.reduction ℚ) (h.reduction (ZMod p))
    (Relative.Affine.model p ℚ h.action) (Relative.Affine.model p (ZMod p) h.action)
    u hu

variable {I : Type} {Q : I → Subgroup T} (f : ∀ i, Supported (Q i) (Letter n) p)

abbrev Form (R : Type) [CommRing R] :=
  Higher.Components (N := fun i => ↥(induced ((elementary (f i)).translation R)))
    (sub (lieRep R n) T) (fun i => act ((elementary (f i)).translation R))

def fromPartition (K : Type) [Field K]
    (D : Higher.Components (N := fun i => ↥(induced ((elementary (f i)).rep K)))
      (sub (lieRep K n) T) (fun i => act ((elementary (f i)).rep K))) :
    Form f K :=
  transportInd (Q := Q) (μ := fun i => (elementary (f i)).rep K)
    (ν := fun i => (elementary (f i)).translation K) D
    (fun i => ((elementary (f i)).comparison K).symm)
    (fun i => (elementary (f i)).reverse_move K)

end LieLattice

end LieVertices

end
end CommutingLifts
