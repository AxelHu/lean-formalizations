module
public import CommutingLifts.LieVerticesGreenPackingMoves
public import CommutingLifts.LieVerticesRelative

/-!
# The signed coflag projector reduces to the prescribed small Lie label.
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

variable {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
    {T : Type} [AddCommGroup T] [Module K T] [Module (MonoidAlgebra K (Sn t)) T]
    [IsScalarTower K (MonoidAlgebra K (Sn t)) T]
local notation "F" => Sections P (Letter n)
local notation "D₀" => Grid.D P

variable (B : Grid P (Letter n)) (a : Letter n)

variable [Nonempty (Letter t)] (ht : 1 ≤ t)
    (r : Retract (MonoidAlgebra K (Sn t)) (lie K t) T)

variable [Fintype (Weyl P)] (S : Sylow p (MulAut P))

include e S B in
theorem precise_slice (hn : 1 ≤ n) (ht : 1 ≤ t) (a : X) :
    ∃ (w : W) (D : Slice K (Weyl P) (Sn t) Y ↥(lie K t)),
      Good p D ∧ D.toLayer = layer s e S B ∧ D.sign = Path.twist K ∧
      D.entry = entry grp s K e B ht a w := by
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
  refine ⟨w,D,⟨?_,?_,?_⟩,rfl,rfl,rfl⟩
  · change IsPGroup p (layer s e S B).U
    rw [layer_U]
    exact unipotent_p grp s S hn
  · change (((layer s e S B).stage.index : ℕ) : K) ≠ 0
    rw [layer_index s e S B hn]
    exact mt (CharP.cast_eq_zero_iff K p _).mp S.not_dvd_index
  · exact spread_entry grp s K e B ht hn a w


variable [Finite (Sections P (Letter n))]
    {D : Slice K (Weyl P) (Sn t) (localRep K grp).asModule ↥(lie K t)} {w : Building K P}
    (hd : D.entry = entry grp s K e B ht a w)

include hd in
theorem reduced :
    D.reduce (system grp s K e B a ht r).projector = r.projector := by
  apply D.entry_determine
  intro x
  rw [hd]
  change put grp s K e a ht r (get grp s K e a ht r
    (pin (coordinates grp s K a) B.slice w ((smallLie K e ht).symm x))) = _
  rw [get_single,LinearEquiv.apply_symm_apply,put_single]
  rfl

include hd in
theorem label_primitive (good : Good p D)
    (hi : Indecomposable (MonoidAlgebra K (Sn t)) T) :
    Primitive (system grp s K e B a ht r).projector := by
  apply detects D.reduce (Chart.Section.idempotent _)
  · rw [reduced grp s K e B a ht r hd]
    exact r.projector_primitive.mpr hi
  · exact fun _ _ hu => D.reflects good.group hu

end Green

end LieVertices

end
end CommutingLifts
