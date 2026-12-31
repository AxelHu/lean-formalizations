module
public import CommutingLifts.LieVerticesGreenFlats
public import CommutingLifts.LieVerticesInducedSupportDirect

/-!
# The stabilizer acts on affine flags, extending the given translation action.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Equiv Flags FlagAction Actual MulAction
open scoped Flags.Symmetry
open Flags.Partition Flags.Partition.Normal
namespace Green

variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ} [Fact p.Prime]
    (h : Source.Elementary P p) (B : Grid P X)

theorem same_action {G H D : Type} [Group G] [Group H] [Lattice D] [BoundedOrder D]
    [Symmetry G D] [Symmetry H D] (g : G) (u : H)
    (h : ∀ a : D, Symmetry.relabel g a = Symmetry.relabel u a)
    (i : Full D) : g • i = u • i := by
  apply Subtype.ext
  rw [Symmetry.data,Symmetry.data]
  exact congrArg (i.val.map) (Function.Embedding.ext h)

theorem same_chains {G H D : Type} [Group G] [Group H] [Lattice D] [BoundedOrder D]
    [Symmetry G D] [Symmetry H D] [Fintype D] (K : Type) [Field K] (g : G) (u : H)
    (h : ∀ i : Full D, g • i = u • i) :
    Symmetry.chains K D G g = Symmetry.chains K D H u := by
  have he : (toPerm g : Perm (Full D)) = toPerm u := Equiv.ext h
  apply congrArg (read (Morse.Matching.transpose_sq (square K _ _)) (LinearEquiv.refl K _))
  apply Subtype.ext
  exact congrArg (perm K) he

abbrev flatOrder :=
  letI := h.abelian
  letI := h.vector
  Flats.symmetry (p := p) B.aff ((MonoidHom.fst _ _).comp B.π) B.aff_formula

theorem flat_left (u : P) :
    letI := h.abelian
    letI := h.vector
    letI := flatOrder h B
    letI := h.action.symmetry (ZMod p)
    ∀ i : Full (AffineSubspace (ZMod p) (Additive P)),
      Subgroup.inclusion B.le_H u • i = u • i := by
  let := h.abelian
  let := h.vector
  let := flatOrder h B
  let := h.action.symmetry (ZMod p)
  exact same_action _ _ (Flats.translation (p := p) B.aff
    ((MonoidHom.fst _ _).comp B.π) B.aff_formula _ u (B.aff_left u))

end Green

end LieVertices

end
end CommutingLifts
