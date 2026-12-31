module
public import CommutingLifts.LieVerticesGreenPaired
public import CommutingLifts.LieVerticesGreenTransportLabel

/-!
# The Green correspondence for every occurrence in the actual list, including isomorphic labels.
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

variable [Fintype (Weyl P)] (B : Grid P (Letter n)) (a : Letter n)

variable {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
    {ι : Type} [Fintype ι] (d : Parts K (Sn n) (lie K n) ι)

def Realizes (L : Catalogue.ListAt t P d) : Prop :=
  ∀ x : d.Occurs P, ∀ {T : Type} [AddCommGroup T] [Module K T]
    [Module (MonoidAlgebra K (Sn t)) T] [IsScalarTower K (MonoidAlgebra K (Sn t)) T],
    Nonempty (L.label x.val ≃ₗ[MonoidAlgebra K (Sn t)] T) →
    Nonempty (Frame (labelRep K e T)) ∧
    ∀ b : Frame (labelRep K e T),
      Pair P ((first K M₀ P S₀).comp (d.summandRet x.val)).projector
        (near M₀ (induction s K e B a b) B.H_le) (full M₀ (induction s K e B a b))

variable [Nonempty (Letter t)] (ht : 1 ≤ t)
    [Finite (Sections P (Letter n))]
    {D : Slice K (Weyl P) (Sn t) (localRep K grp).asModule ↥(lie K t)}
    {w : Building K P} (hd : D.entry = entry grp s K e B ht a w)
    (gd : Good p D)
    (c : Model K P (Ambient K (Sn n) (lie K n) P
      (Source.Elementary.affine (Counting.elementary s) K))
      (Room K (Weyl P) (localRep K grp).asModule))
    (hl : Aligned c)
    (ha : ReadsAll B.H_le (extension (Counting.elementary s) B K) (orbitSign B K) c)

include hd gd ha in
theorem realizes (hn : 1 ≤ n) (L : Catalogue.ListAt t P d)
    (eq : L.label = Regular.label (trim c hl) d D) : Realizes s K B a e d L := by
  intro x T _ _ _ _ hx
  obtain ⟨hi,hp⟩ := L.entry x
  rw [eq] at hx hi hp
  let v := localize P (d.p x.val)
  have hv : IsIdempotentElem v := (d.prim x.val).idem.map _
  let q := D.reduce ((trim c hl).realize v)
  have hq : IsIdempotentElem q := (hv.map (trim c hl).realize).map D.reduce
  obtain ⟨r,hr,it,pt⟩ := transfer_label q hq hi hp hx
  refine ⟨label_frame grp s K e hn r pt,?_⟩
  intro b
  exact paired grp s K e B a ht r hd gd (d.summandRet x.val) c hl ha it
    (d.indecomp x.val) x.property hr b

end Green

end LieVertices

end
end CommutingLifts
