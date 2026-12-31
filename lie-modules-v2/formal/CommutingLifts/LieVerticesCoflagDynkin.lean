module
public import CommutingLifts.LieVerticesRootDimension

/-!
# The signed equivariant coflag comparison with the left Dynkin ideal over any field
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}

namespace Path

open Equiv Word Dynkin

variable (K : Type) [Field K] {n : ℕ} [Nonempty (Letter n)]

open Actual

/-- On ordinary words this is the sum of path evaluations with **no**
letter-dependent signs. The orientation twist comes from permuting columns. -/
def dynkin (hn : 1 ≤ n) : Coh (Letter n) K ≃ₗ[K] lie K n :=
  ((LinearEquiv.ofInjective _ (injective K hn)).trans
    (LinearEquiv.ofEq _ _ (images K hn))).trans
      (LinearEquiv.ofInjective (readLie K n) faithful).symm

theorem dynkin_apply (hn : 1 ≤ n) (v : Coh (Letter n) K) :
    readLie K n (dynkin K hn v) = encode K v := by
  rw [dynkin,LinearEquiv.trans_apply,LinearEquiv.ofInjective_symm_apply]
  rfl

theorem twist_action (hn : 1 ≤ n) (g : Sn n) (v : Coh (Letter n) K) :
    dynkin K hn (Rho (Letter n) K g v) = twist K g • act K _ _ g (dynkin K hn v) := by
  apply Word.faithful
  rw [dynkin_apply,map_smul,read_action,dynkin_apply,encode_action]

open FlagAction Symmetry

theorem read_dynkin (hn : 1 ≤ n) (g : Sn n) :
    FlagAction.read (square K _ _) (dynkin K hn)
        (cyclePerm (MulAction.toPerm g) (matrix K g)) =
      twist K g • act K _ (lie K n) g := by
  rw [read_conjugate]
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (dynkin K hn).surjective v
  change dynkin K hn (Rho (Letter n) K g ((dynkin K hn).symm _)) = _
  rw [LinearEquiv.symm_apply_apply,twist_action]
  rfl

theorem lie_dimension (hn : 1 ≤ n) :
    finrank K (lie K n) = (n-1).factorial := by
  rw [← (dynkin K hn).finrank_eq,dimension K (Classical.arbitrary (Letter n))]
  simp [Letter,Nat.card_Icc]

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
