module
public import CommutingLifts.LieVerticesLadderLie
public import CommutingLifts.LieVerticesLadderFirst
public import CommutingLifts.LieVerticesChartTransferPush
public import CommutingLifts.LieVerticesMapInduceResidue

/-!
# Integral and localized positive cohomology on a p-subgroup
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Higher Higher.PrimeLine
namespace LieLattice

variable {p n : ℕ} [hp : Fact p.Prime]

attribute [local instance] MapLift.tower

variable {A L : Type} [AddCommGroup A] [AddCommGroup L]

def remove_localization (f : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl f]
    (ha : ∀ x : A, p • x = 0) : A ≃ₗ[ℤ] L := by
  let := AddCommGroup.zmodModule (n := p) ha
  let g := MapInduce.residue (p := p) f (LinearMap.id : A →ₗ[ℤ] A)
  have h (x : A) : g (f x) = x := MapInduce.residue_apply _ _ _
  apply LinearEquiv.ofLinearMap f g _ (LinearMap.ext h)
  apply IsLocalizedModule.ext (primeIdeal p).primeCompl f (IsLocalizedModule.map_units f)
  exact LinearMap.ext (fun x => congrArg f (h x))

variable {T : Subgroup (Sn n)}

def positive_local (hn : 1 ≤ n) (ht : IsPGroup p T) (s : ℕ) :
    GroupH (Norms.sub (lieRep ℤ n) T) (s+1) ≃ₗ[ℤ]
      GroupH (Norms.sub (lieRep (Zp p) n) T) (s+1) := by
  let := local_lie p n
  have h := ChartTransfer.push_localized (primeIdeal p).primeCompl
    (Norms.sub (lieRep ℤ n) T) (Norms.sub (lieRep (Zp p) n) T)
    (localLie p n) (fun g => localLie_move p n g.val) (s+1)
  exact @remove_localization p hp _ _ _ _ _ h (elementary_torsion hn ht s)

end LieLattice

end LieVertices

end
end CommutingLifts
