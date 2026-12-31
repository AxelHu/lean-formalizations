module
public import CommutingLifts.LieVerticesLocalSignAction

/-!
# Signed local coflags are the induction of the twisted upper factor times the Lie ideal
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

/-- The stabilizer action before induction. -/
def signedFibre : Representation K B.inc.range (W ⊗[K] T) :=
  (chart s B a).fibre (upperCharacter K P t) (labelRep K e T)

omit [Fact p.Prime] [CharP K p] [Nonempty (Letter t)] in
theorem signedFibre_apply (h : B.inc.range) (w : W) (v : T) :
    signedFibre s K e B a h (w ⊗ₜ[K] v) =
      ((Grid.epsilon K P (linear s h.val)) ^ t • upperAction K P (linear s h.val) w)
        ⊗ₜ[K] act K (Sn t) T (e.permCongrHom (onSlots P h.val)) v := by
  change (Grid.epsilon K P (linear s h.val)) ^ t •
    labelRep K e T (linear s h.val,onSlots P h.val) (w ⊗ₜ[K] v) = _
  rw [label_pure,TensorProduct.smul_tmul']

omit [Fact p.Prime] [CharP K p] [Nonempty (Letter t)] in
theorem signedFibre_inc (d : Grid.D P) (w : W) (v : T) :
    signedFibre s K e B a ⟨_,d,rfl⟩ (w ⊗ₜ[K] v) =
      ((Grid.epsilon K P d.1) ^ t • upperAction K P d.1 w)
        ⊗ₜ[K] act K (Sn t) T (e.permCongrHom d.2) v := by
  rw [signedFibre_apply]
  simp only [B.linear_inc,B.slots_inc]

variable [Finite (Sections P (Letter n))]

def signedFormula :
    Y ≃ₗ[K] Norms.induced (signedFibre s K e B a) :=
  (allLie grp s K e a ht).symm.trans
    ((chart s B a).inducedEquiv (upperCharacter K P t) (labelRep K e T))

theorem signedFormula_move (g : Weyl P) (y : Y) :
    signedFormula grp s K e B a ht (signedLocal grp s K g y) =
      Norms.act (signedFibre s K e B a) g (signedFormula grp s K e B a ht y) := by
  obtain ⟨x,rfl⟩ := (allLie grp s K e a ht).surjective y
  have eval (v : F → W ⊗[K] T) :
      signedFormula grp s K e B a ht (allLie grp s K e a ht v) =
        (chart s B a).inducedEquiv (upperCharacter K P t) (labelRep K e T) v := by
    exact congrArg ((chart s B a).inducedEquiv (upperCharacter K P t) (labelRep K e T))
      ((allLie grp s K e a ht).symm_apply_apply v)
  rw [signed_move grp s K e B a,eval,eval]
  exact (chart s B a).induced_move (upperCharacter K P t) (labelRep K e T) g x

/-- Signed action of a lift on the original coflag module. -/
theorem induced_local (g : NormGroup P) (y : Y) :
    signedFormula grp s K e B a ht
      (Path.twist K g.val • act K (Weyl P) Y (toWeyl P g) y) =
      Norms.act (signedFibre s K e B a) (toWeyl P g) (signedFormula grp s K e B a ht y) := by
  rw [← letterCharacter_lift s K B]
  exact signedFormula_move grp s K e B a ht _ _

end Green

end LieVertices

end
end CommutingLifts
