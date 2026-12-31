module
public import CommutingLifts.LieVerticesOrbitSpread

/-!
# A certified regular slice over the actual smaller Lie ideal in every rank
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin MulAction Equiv
namespace Flags.Partition.Normal
open scoped Symmetry TensorProduct
open _root_.CommutingLifts.LieVertices.Small
variable {n p : ℕ} {P : Subgroup (Sn n)} [Fact p.Prime]
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)
    (K : Type) [Field K] [CharP K p]

open _root_.CommutingLifts.LieVertices.Regular
local notation "X" => Letter n
local notation "J" => Index P (Letter n)
local notation "Z" => OrbitCoh K P (Letter n)
local notation "W" => Building K P
local notation "Y" => Representation.asModule (localRep K grp)
variable {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
variable (S : Sylow p (MulAut P)) (B : Grid P (Letter n))

variable [Nonempty (Letter t)] (ht : 1 ≤ t)

variable [Fintype (Weyl P)]

theorem entry_basis (hn : 1 ≤ n) (a : X) :
    ∃ w, Function.Bijective (expansion ((act K (Weyl P) Y).comp (layer s e S B).U.subtype)
      (entry grp s K e B ht a w)) := by
  obtain ⟨w,hw⟩ := regular_basis grp s K S B hn a
  refine ⟨w,?_⟩
  rw [layer_U]
  exact change_first (restriction grp s K S) _ (smallLie K e ht).symm hw

include e S B in
theorem local_slice (hn : 1 ≤ n) (ht : 1 ≤ t) :
    ∃ D : Slice K (Weyl P) (Sn t) Y ↥(lie K t),
      Good p D ∧ D.toLayer = layer s e S B ∧ D.sign = Path.twist K := by
  let a : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨w,hw⟩ := entry_basis grp s K e S B ht hn a
  let D : Slice K (Weyl P) (Sn t) Y ↥(lie K t) := {
    toLayer := layer s e S B
    entry := entry grp s K e B ht a w
    sign := Path.twist K
    nz := fun h hz => by
      have htw := Path.twist_sq K h
      rw [hz,zero_mul] at htw
      exact zero_ne_one htw
    step := entry_step grp s K e S B ht a w
    regular := hw }
  refine ⟨D,⟨?_,?_,?_⟩,rfl,rfl⟩
  · change IsPGroup p (layer s e S B).U
    rw [layer_U]
    exact unipotent_p grp s S hn
  · change (((layer s e S B).stage.index : ℕ) : K) ≠ 0
    rw [layer_index s e S B hn]
    exact mt (CharP.cast_eq_zero_iff K p _).mp S.not_dvd_index
  · exact spread_entry grp s K e B ht hn a w

end Flags.Partition.Normal

end LieVertices

end
end CommutingLifts
