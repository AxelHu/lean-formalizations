module
public import CommutingLifts.LieVerticesLocalSignFormula

/-!
# The induced representation at each free elementary abelian subgroup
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

/-- The condition on t just counts the orbits on the actual letters. -/
theorem local_formula (hn : 1 ≤ n) (count : Nat.card J = t) :
    ∃ (B : Grid P X) (a : X) (e : J ≃ Letter t)
      (u : Y ≃ₗ[K] Norms.induced (signedFibre s K e B a)),
      (∀ (g : NormGroup P) (y : Y),
        u (Path.twist K g.val • act K (Weyl P) Y (toWeyl P g) y) =
          Norms.act (signedFibre s K e B a) (toWeyl P g) (u y)) ∧
      (∀ (d : Grid.D P) (w : W) (v : T),
        signedFibre s K e B a ⟨_,d,rfl⟩ (w ⊗ₜ[K] v) =
          ((Grid.epsilon K P d.1) ^ t • upperAction K P d.1 w)
            ⊗ₜ[K] act K (Sn t) T (e.permCongrHom d.2) v) := by
  let x : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let : Nonempty J := ⟨label P x⟩
  have ht : 1 ≤ t := count ▸ Nat.card_pos (α := J)
  let : Nonempty (Letter t) := ⟨⟨1,mem_Icc.mpr ⟨le_rfl,ht⟩⟩⟩
  let j : J ≃ Letter t := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,count]
    simp [Letter,Nat.card_Icc])
  obtain ⟨C⟩ := Grid.exists_grid s
  let : Finite (Sections P X) := Finite.of_equiv _ (C.affineSections s x)
  exact ⟨C,x,j,signedFormula grp s K j C x ht,induced_local grp s K j C x ht,
    signedFibre_inc s K j C x⟩

end Green

end LieVertices

end
end CommutingLifts
