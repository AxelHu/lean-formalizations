module
public import CommutingLifts.LieVerticesGreenTwoInductions
public import CommutingLifts.LieVerticesGreenInduction

/-!
# The induction modules in the Green formula without choices of projectors.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin MulAction Equiv
open Flags.Partition Flags.Partition.Normal
namespace Green
open scoped Flags.Symmetry TensorProduct
open _root_.CommutingLifts.LieVertices.Small
open _root_.CommutingLifts.LieVertices.Regular

variable {n p : ℕ} {P : Subgroup (Sn n)} [Fact p.Prime]
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)
    (K : Type) [Field K] [CharP K p]

local notation "X" => Letter n
local notation "J" => Index P (Letter n)
local notation "Z" => OrbitCoh K P (Letter n)
local notation "W" => Building K P
local notation "Y" => Representation.asModule (localRep K grp)

open FlagAction Flags.Symmetry
open scoped Flags.Partition Flags.Boolean Flags.Flat

local notation "M₀" => ((lie K n) : Type)
local notation "S₀" => Source.Elementary.affine (Counting.elementary s) K

variable (B : Grid P (Letter n)) {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
    (T : Type) [AddCommGroup T] [Module K T] [Module (MonoidAlgebra K (Sn t)) T]
    [IsScalarTower K (MonoidAlgebra K (Sn t)) T]

abbrev isotropy := (extension (Counting.elementary s) B K).tprod ((labelRep K e T).comp B.π)
section
variable {G S V : Type} [Group G] {H L : Subgroup G}
    [AddCommGroup S] [Module K S] [AddCommGroup V] [Module K V]
    (σ : Representation K H S) (τ : Representation K H V)

abbrev whole := (inducedRep K H (σ.tprod τ).asModule).asModule
abbrev inside (h : H ≤ L) :=
  (inducedRep K (H.subgroupOf L) (InducedCorner.pullRep h (σ.tprod τ)).asModule).asModule
end

abbrev returned := whole K (extension (Counting.elementary s) B K) ((labelRep K e T).comp B.π)
abbrev correspondent := inside K (extension (Counting.elementary s) B K)
  ((labelRep K e T).comp B.π) B.H_le

omit [CharP K p] in
theorem isotropy_action (g : B.H) (x : S₀) (w : W) (v : T) :
    isotropy s K B e T g (x ⊗ₜ[K] (w ⊗ₜ[K] v)) =
      extension (Counting.elementary s) B K g x ⊗ₜ[K]
      (upperAction K P (B.π g).1 w ⊗ₜ[K]
        act K (Sn t) T (e.permCongrHom (B.π g).2) v) := by
  exact congrArg (fun y => extension (Counting.elementary s) B K g x ⊗ₜ[K] y)
    (label_pure K e (B.π g) w v)

end Green

end LieVertices

end
end CommutingLifts
