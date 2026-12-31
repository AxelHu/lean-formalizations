module
public import CommutingLifts.LieVerticesGreenFixedSign
public import CommutingLifts.LieVerticesLieTracked
public import CommutingLifts.LieVerticesGreenFromAction

/-!
# A simultaneous mixed model for the Lie ideal and the induced translation source.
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

include a in
theorem actual_model :
    ∃ c : Model K P B₀ R₀, Aligned c ∧
      ReadsAll B.H_le (extension (Counting.elementary s) B K) (orbitSign B K) c := by
  let h := Counting.elementary s
  let := h.abelian
  let := h.vector
  let := flatOrder h B
  let := h.action.symmetry (ZMod p)
  let : Nonempty X := ⟨a⟩
  have hn : 1 ≤ n := (Finset.mem_Icc.mp a.property).1.trans (Finset.mem_Icc.mp a.property).2
  obtain ⟨e,he⟩ := fibre_action h B K
  obtain ⟨m,hm⟩ := fixed_sign h B K
  let z := up (Sn n) (Setoid X) K
  have hl (u : NormGroup P) :
      read (restricted_square grp z.hd z.square) (localRep K grp).asModuleEquiv.symm
        (cyclePerm (localPerm _ u) (local_entries z.hd u)) =
          act K (Weyl P) Y (toWeyl P u) :=
    rho_read (weylHom P _) (weyl_entries z.hd) (restricted_square grp z.hd z.square)
      (toWeyl P u)
  have signs (g : Sn n) : character K X g = Path.twist K g := by
    unfold Path.twist character
    dsimp only [MonoidHom.coe_mk,OneHom.coe_mk]
    congr 4
    apply Subsingleton.elim
  have hs (g : Sn n) : character K X g * character K X g = 1 := by
    rw [signs,Path.twist_sq]
  have hf (g : Sn n) : read z.square (Path.dynkin K hn) (cyclePerm (toPerm g) (z.hd g)) =
      character K X g • act K (Sn n) M₀ g := by
    rw [signs]
    exact Path.read_dynkin K hn g
  have hc := common_action B.le_H B.H_le (fibre_left h B) grp (fibre h K) (fibre_diff h B K)
    e (character K X) hs (extension h B K) (orbitSign B K)
    (restrict_ext h B K) he m hm z (Path.dynkin K hn) (localRep K grp).asModuleEquiv.symm
    hf hl (degrees h K s a)
  exact hc

end Green

end LieVertices

end
end CommutingLifts
