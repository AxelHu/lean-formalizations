module
public import CommutingLifts.LieVerticesGreenFibreFixed

/-!
# Read an integral scalar in an arbitrary line coordinate.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Equiv
open Flags Flags.Symmetry Flags.Partition.Normal
open scoped Flags.Boolean Flags.Symmetry Flags.Flat
namespace Green

variable {X : Type} [Fintype X] [DecidableEq X] {P : Subgroup (Perm X)} {p : ℕ}
    [Fact p.Prime] (h : Source.Elementary P p) (B : Grid P X)
    (K : Type) [Field K] [CharP K p]

omit [CharP K p] in
theorem integer_line {Y : Type} [Fintype Y] [DecidableEq Y] {d : Matrix Y Y K}
    (sq : d*d = 0) (e : Homology (lin d) ≃ₗ[K] K) (f : Perm Y)
    (hf : ∀ i j, d (f i) (f j) = d i j) (z : ℤ)
    (hz : (Move.hom f hf).toLinearMap = z • LinearMap.id) (x : K) :
    read sq e (cyclePerm f hf) x = (z : K)*x := by
  obtain ⟨v,rfl⟩ := e.surjective x
  have h : read sq (LinearEquiv.refl K _) (cyclePerm f hf) v = Move.hom f hf v := by
    obtain ⟨u,rfl⟩ := (boundaries _).mkQ_surjective v
    refine (read_mk sq (LinearEquiv.refl K _) _ u).trans ?_
    exact (Move.transport f hf u ⟨_,preserves (cyclePerm f hf) u⟩
      (fun i => permutation_at _ _ _)).symm
  have c : Move.hom f hf v = z • v := LinearMap.congr_fun hz v
  have b := read_change sq (LinearEquiv.refl K _) e (cyclePerm f hf) v
  rw [h,c,map_zsmul] at b
  exact b.trans (by rw [← Int.cast_smul_eq_zsmul K,smul_eq_mul])

local notation "A" => AffineSubspace (ZMod p) (Additive P)
local notation "J" => Full (Set X)
local notation "Z" => Full (Set X) × Full (AffineSubspace (ZMod p) (Additive P))

abbrev orbitSign (g : B.H) : K :=
  character K (Partition.Index P X) (slots P X (Subgroup.inclusion B.H_le g))

abbrev fibreTurn :
    letI := h.abelian
    letI := h.vector
    letI := flatOrder h B
    letI := h.action.symmetry (ZMod p)
    (g : B.H) → Cells.Turn (Subgroup.inclusion B.H_le g) Z :=
  letI := h.abelian
  letI := h.vector
  letI := flatOrder h B
  letI := h.action.symmetry (ZMod p)
  Cells.lift B.le_H B.H_le (fibre_left h B)

omit [DecidableEq X] [Fintype X] in
theorem fixed_square_turn :
    letI := h.abelian
    letI := h.vector
    letI := flatOrder h B
    letI := h.action.symmetry (ZMod p)
    ∀ (g : B.H) (x : fixedPoints P J),
      (fibreTurn h B g).onFibre (delete h x) =
        delete h (weylHom P J (toWeyl P (Subgroup.inclusion B.H_le g)) x) := by
  let := h.abelian
  let := h.vector
  let := flatOrder h B
  let := h.action.symmetry (ZMod p)
  intro g x
  apply Subtype.ext
  apply Prod.ext
  · exact same_action g g.val (fun _ : Set X => rfl) x.val
  · exact fixed_ends g

end Green

end LieVertices

end
end CommutingLifts
