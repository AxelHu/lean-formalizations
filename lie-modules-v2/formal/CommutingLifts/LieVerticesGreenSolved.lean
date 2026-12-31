module
public import CommutingLifts.LieVerticesGreenAnswer
public import CommutingLifts.LieVerticesGreenExactly

/-!
# The full Green conclusion for all labels, in terms of the actual modules.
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
local notation "B₀" => Ambient K (Sn n) M₀ P S₀
local notation "R₀" => Room K (Weyl P) Y

variable (B : Grid P (Letter n)) (a : Letter n)

variable {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
    {ι : Type} [Fintype ι] (d : Parts K (Sn n) (lie K n) ι)

def Concludes (L : Catalogue.ListAt t P d) : Prop :=
  ∀ x : d.Occurs P, ∀ {T : Type} [AddCommGroup T] [Module K T]
    [Module (MonoidAlgebra K (Sn t)) T] [IsScalarTower K (MonoidAlgebra K (Sn t)) T],
    Nonempty (L.label x.val ≃ₗ[MonoidAlgebra K (Sn t)] T) →
      Answer s K B e T (d.summand x.val)

theorem concludes (hn : 1 ≤ n) {L : Catalogue.ListAt t P d}
    (hl : Realizes s K B a e d L) : Concludes s K B e d L := by
  intro x T _ _ _ _ hf
  obtain ⟨⟨b⟩,hb⟩ := hl x hf
  exact answer s K B e T a b (d.summandRet x.val) hn (hb b)

theorem green (hn : 1 ≤ n) (count : Nat.card (Index P (Letter n)) = t) :
    ∃ (B : Grid P X) (e : Index P X ≃ Letter t) (L : Catalogue.ListAt t P d),
      Concludes s K B e d L := by
  obtain ⟨B,a,e,L,h⟩ := complete s K d hn count
  exact ⟨B,e,L,concludes s K B a e d hn h⟩

end Green

end LieVertices

end
end CommutingLifts
