module
public import CommutingLifts.LieVerticesGreenList

/-!
# The Green pair for the full Lie catalogue, simultaneously for all projective labels.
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

include grp in
theorem given_chart (hn : 1 ≤ n) [Nonempty (Letter t)] (ht : 1 ≤ t) :
    ∃ L : Catalogue.ListAt t P d, Realizes s K B a e d L := by
  let : Finite (Sections P X) := Nat.finite_of_card_ne_zero
    (by rw [section_card s hn];exact pow_ne_zero _ (ne_of_gt Nat.card_pos))
  let S : Sylow p (MulAut P) := Classical.arbitrary _
  obtain ⟨w,D,gd,_,_,hd⟩ := precise_slice grp s K e B S hn ht a
  obtain ⟨c,hl,ha⟩ := actual_model grp s K B a
  let v := trim c hl
  let : FiniteDimensional K M₀ := lie_finite K n
  let : StablePowers (End K M₀) := StablePowers.finite_dimension K _
  let : FiniteDimensional K Y := Module.Finite.equiv (localRep K grp).asModuleEquiv.symm
  let : StablePowers (End K Y) := StablePowers.finite_dimension K _
  obtain ⟨κ,fκ,⟨r⟩⟩ := v.refinement d
  let L : Catalogue.ListAt t P d := {
    idx := Σ i, κ i
    finite := inferInstance
    small := row v d r gd
    via := bijection v gd d r
    label := Regular.label v d D
    agree := identified v gd d r
    same := label_same v gd d r }
  exact ⟨L,realizes grp s K B a e d ht hd gd c hl ha hn L rfl⟩

omit [Fintype (Weyl P)] in
theorem complete (hn : 1 ≤ n) (count : Nat.card (Index P (Letter n)) = t) :
    ∃ (B : Grid P X) (a : X) (e : Index P X ≃ Letter t) (L : Catalogue.ListAt t P d),
      Realizes s K B a e d L := by
  let x : X := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let : Nonempty J := ⟨Flags.Partition.label P x⟩
  have ht : 1 ≤ t := count ▸ Nat.card_pos (α := Index P X)
  let : Nonempty (Letter t) := ⟨⟨1,mem_Icc.mpr ⟨le_rfl,ht⟩⟩⟩
  let j : J ≃ Letter t := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,count]
    simp [Letter,Nat.card_Icc])
  obtain ⟨z⟩ := Grid.exists_grid s
  let : Fintype (Weyl P) := Fintype.ofFinite _
  exact ⟨z,x,j,given_chart (Counting.elementary s).pgroup s K z x j d hn ht⟩

end Green

end LieVertices

end
end CommutingLifts
