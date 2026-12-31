module
public import CommutingLifts.LieVerticesFlagHeights
public import CommutingLifts.LieVerticesIntervalAction

/-!
# The unit classes of maximal flags generate homology and are transported without scalars
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags.Ranked
variable {D : Type} [Lattice D] [BoundedOrder D] {r : D → ℕ} (hr : StrictMono r)

open Cut
variable [Fintype D] (K : Type) [Field K] (a : Rule (⊥ : D) ⊤)
    (ha : a.Single (r ⊤))

omit [Fintype D] in
include ha in
theorem cell_length (x : a.cells) : x.val.val.card = r ⊤ + 1 := by
  have h := ha x.val x.property
  rw [rank] at h
  omega

include ha hr in
theorem coord (x : a.cells) :
    a.coordinates K ha (q K (unitCycle K hr x.val (cell_length a ha x))) =
      Pi.single x 1 := by
  have hz : ∀ i, (unitCycle K hr x.val (cell_length a ha x)).val (a.mate i) = 0 := by
    intro i
    apply Pi.single_eq_of_ne
    intro he
    obtain ⟨j,_,hj,_⟩ := a.points i
    rw [he,x.property] at hj
    cases hj
  ext y
  rw [a.at_cell ha K _ hz]
  change (Pi.single x.val 1 : Full D → K) y.val = _
  simp [Pi.single_apply,Subtype.val_inj]

include ha hr in
theorem test (f : End K (H K (⊥ : D) ⊤))
    (hf : ∀ (x : Full D) (hx : x.val.card = r ⊤ + 1), f (q K (unitCycle K hr x hx)) = 0) :
    f = 0 := by
  let e := a.coordinates K ha
  have he : ∀ i : a.cells, f (e.symm (Pi.single i 1)) = 0 := by
    intro i
    rw [← coord hr K a ha i]
    change f (e.symm (e _)) = 0
    rw [e.symm_apply_apply]
    apply hf
  apply LinearMap.ext
  intro y
  let w := e y
  have hw : ∑ i : a.cells, w i • (Pi.single i 1 : a.cells → K) = w := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← e.symm_apply_apply y]
  change f (e.symm w) = 0
  rw [← hw]
  simp only [map_sum,map_smul,he,smul_zero,sum_const_zero]

variable {G : Type} [Group G] [Symmetry G D]
open scoped Symmetry

omit [Fintype D] in
theorem moved_length (g : G) (x : Full D) (hx : x.val.card = r ⊤ + 1) :
    (g • x).val.card = r ⊤ + 1 := by
  rw [Symmetry.data,card_map,hx]

theorem act (hr : StrictMono r) (g : G) (x : Full D) (hx : x.val.card = r ⊤ + 1) :
    outer (d := Symmetry.mat D K) (Symmetry.matrix (G := G) K) (square K _ _) g
      (q K (unitCycle K hr x hx)) =
      q K (unitCycle K hr (g • x) (moved_length g x hx)) := by
  refine (Move.rho_eq (d := Symmetry.mat D K) (MulAction.toPermHom G (Full D))
    (Symmetry.matrix (G := G) K) (square K _ _) g (q K (unitCycle K hr x hx))).trans ?_
  apply Move.transport
  intro y
  change (Pi.single (g • x) 1 : Full D → K) (g • y) = (Pi.single x 1 : Full D → K) y
  simp [Pi.single_apply]

end Flags.Ranked

end LieVertices

end
end CommutingLifts
