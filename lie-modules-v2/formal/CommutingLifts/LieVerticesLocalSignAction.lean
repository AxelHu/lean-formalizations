module
public import CommutingLifts.LieVerticesLocalSignInduce
public import CommutingLifts.LieVerticesLocalSignFrame
public import CommutingLifts.LieVerticesTranslationCharacter

/-!
# The two signs cancel on the lower Lie factor in positive characteristic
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
local notation "W" => Building K P
local notation "Y" => Representation.asModule (localRep K grp)

variable {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
local notation "F" => Sections P (Letter n)
local notation "T" => lie K t

variable (B : Grid P (Letter n)) (a : Letter n)
    [Nonempty (Letter t)] (ht : 1 ≤ t)

def upperCharacter (P : Subgroup (Sn n)) (t : ℕ) : Grid.D P →* K where
  toFun d := (Grid.epsilon K P d.1) ^ t
  map_one' := by
    change (Grid.epsilon K P 1) ^ t = 1
    rw [map_one,one_pow]
  map_mul' d f := by rw [Prod.fst_mul,map_mul,mul_pow]

def letterCharacter : Weyl P →* K :=
  ((upperCharacter K P (Fintype.card J)) * (orientation K P)).comp
    ((linear s).prod (onSlots P))

include B in
theorem letterCharacter_lift (g : NormGroup P) :
    letterCharacter s K (toWeyl P g) = Path.twist K g.val :=
  by
    let : DecidableEq (Letter n) := (inferInstance : LinearOrder (Letter n)).toDecidableEq
    have h := (B.parity_lift s K g).symm
    refine Eq.trans ?_ h
    unfold letterCharacter orientation upperCharacter Grid.epsilon Grid.parity
    simp only [MonoidHom.comp_apply,MonoidHom.prod_apply,MonoidHom.mul_apply,
      MonoidHom.coe_mk,OneHom.coe_mk]
    congr!

include e in
omit [Fact p.Prime] [CharP K p] [Nonempty (Letter t)] in
theorem orbit_count : Fintype.card J = t := by
  rw [Fintype.card_congr e]
  change Fintype.card ↥(Icc 1 t) = _
  rw [Fintype.card_coe,Nat.card_Icc]
  omega

include e in
omit [Fact p.Prime] [CharP K p] [Nonempty (Letter t)] in
theorem letterCharacter_cancel (g : Weyl P) :
    letterCharacter s K g * orientation K P ((chart s B a).pr g) =
      upperCharacter K P t ((chart s B a).pr g) := by
  change upperCharacter K P (Fintype.card J) ((chart s B a).pr g) *
    orientation K P ((chart s B a).pr g) * _ = _
  rw [mul_assoc,sign_sq,mul_one,orbit_count e]

def signedLocal : Representation K (Weyl P) Y :=
  Chart.weighted (letterCharacter s K) (act K (Weyl P) Y)

variable [Finite (Sections P (Letter n))]

theorem signed_move (g : Weyl P) (x : F → W ⊗[K] T) :
    signedLocal grp s K g (allLie grp s K e a ht x) =
      allLie grp s K e a ht
        ((chart s B a).move (upperCharacter K P t) (labelRep K e T) g x) := by
  have h : act K (Weyl P) Y g (allLie grp s K e a ht x) =
      allLie grp s K e a ht
        ((chart s B a).move (orientation K P) (labelRep K e T) g x) :=
    put_move grp s K e B a ht (fullLie K t) g x
  change letterCharacter s K g • act K (Weyl P) Y g (allLie grp s K e a ht x) = _
  rw [h,← map_smul]
  apply congrArg (allLie grp s K e a ht)
  funext i
  rw [Pi.smul_apply,Chart.move_apply,Chart.move_apply,← mul_smul,letterCharacter_cancel s K e B a]

end Green

end LieVertices

end
end CommutingLifts
