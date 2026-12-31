module
public import CommutingLifts.LieVerticesFlagOrbits

/-!
# Identifying a local flag matrix with the entire complex of the fixed lattice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction

namespace Flags

variable {D G : Type} [Group G] [Lattice D] [BoundedOrder D]

namespace Symmetry
variable [Symmetry G D]

def stable (P : Subgroup G) (D : Type) [Lattice D] [Symmetry G D] : Sublattice D where
  carrier := {i | ∀ g : P, relabel g.val i = i}
  supClosed' := by
    intro x hx y hy g
    exact ((relabel g.val).map_sup x y).trans (congrArg₂ (· ⊔ ·) (hx g) (hy g))
  infClosed' := by
    intro x hx y hy g
    exact ((relabel g.val).map_inf x y).trans (congrArg₂ (· ⊓ ·) (hx g) (hy g))

variable (P : Subgroup G)

scoped instance bounds : BoundedOrder (stable P D) where
  top := ⟨⊤,fun g => (relabel g.val).map_top⟩
  bot := ⟨⊥,fun g => (relabel g.val).map_bot⟩
  le_top _ := le_top (α := D)
  bot_le _ := bot_le (α := D)

def forget (P : Subgroup G) (D : Type) [Lattice D] [Symmetry G D] :
    (stable P D) ↪o D := OrderEmbedding.subtype (· ∈ stable P D)

def imageFlag (x : Full (stable P D)) : Full D :=
  Send.send (forget P D) rfl rfl x

theorem stableFlag (x : Full (stable P D)) : imageFlag P x ∈ fixedPoints P (Full D) := by
  intro g
  apply (fixes_flag g.val _).mpr
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact j.property g

def fixed (P : Subgroup G) (D : Type) [Lattice D] [BoundedOrder D] [Symmetry G D] :
    Full (stable P D) ≃ fixedPoints P (Full D) :=
  Equiv.ofBijective (fun x => ⟨imageFlag P x,stableFlag P x⟩) (by
    constructor
    · intro x y h
      exact Send.injective (forget P D) rfl rfl (congrArg Subtype.val h)
    · intro y
      have he (i : D) (hi : i ∈ y.val.val) : ∃ a, forget P D a = i :=
        ⟨⟨i,fun g => (fixes_flag g.val y.val).mp (y.property g) i hi⟩,rfl⟩
      obtain ⟨x,hx⟩ := Send.range (forget P D)
        (show forget P D ⊥ = ⊥ from rfl) (show forget P D ⊤ = ⊤ from rfl) y.val he
      exact ⟨x,Subtype.ext hx⟩)

theorem fixed_grade (x : Full (stable P D)) : rank (fixed P D x).val = rank x :=
  Send.preserves_rank (forget P D) rfl rfl x

theorem fixed_matrix (K : Type) [Field K] (x y : Full (stable P D)) :
    coboundary K (⊥ : D) ⊤ (fixed P D x).val (fixed P D y).val =
      coboundary K (⊥ : stable P D) ⊤ x y :=
  Send.differential (forget P D) rfl rfl K x y

end Symmetry
end Flags

end LieVertices

end
end CommutingLifts
