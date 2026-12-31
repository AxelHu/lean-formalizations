module
public import CommutingLifts.LieVerticesRelativeSectionCount

/-!
# The relative rank product over any nontrivial commutative coefficient ring
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}


open Module

variable [Fintype P]

theorem frame_rank (R : Type) [CommRing R] [Nontrivial R] (d : Frame E Y) :
    finrank R (St R E Y) = Fintype.card d.Index :=
  (d.coords R R).finrank_eq.trans (finrank_pi R)

theorem rank_product (R : Type) [CommRing R] [Nontrivial R] (q : ℕ)
    (hc : ∀ {E H : P}, Cut E H → Nat.card (Sections E H) = q ^ dim H) (hy : Y ≤ E) :
    finrank R (St R E Y) = ∏ j ∈ Ico (dim Y) (dim E), (q ^ j - 1) := by
  generalize hd : dim E - dim Y = d
  induction d generalizing E with
  | zero =>
    have he := dim_eq hy (by omega)
    subst E
    rw [frame_rank R (Frame.emptyFrame Y)]
    simp [Frame.emptyFrame]
    exact Fintype.card_unique
  | succ d ih =>
    have ht : Y < E := lt_of_le_of_ne hy (by rintro rfl; omega)
    obtain ⟨H,h,hY⟩ := cut_above ht
    obtain ⟨b⟩ := Frame.exists_frame hY
    obtain ⟨o⟩ := h.has_point
    rw [frame_rank R (Frame.step h hY o b)]
    change Fintype.card ({i : Sections E H // i ≠ o} × b.Index) = _
    rw [Fintype.card_prod,Fintype.card_subtype_compl (fun i => i = o),
      ← Nat.card_eq_fintype_card,hc h,← frame_rank R b,ih hY (by have := h.gap; omega),
      h.gap,prod_Ico_succ_top (dim_le hY),mul_comm]
    simp

namespace Primal

open OrderDual

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype K] [Fintype (Space K V)]

theorem relative_rank (R : Type) [CommRing R] [Nontrivial R] (D : Submodule K V) :
    finrank R (relative R D) =
      ∏ j ∈ Ico (finrank K V - finrank K D) (finrank K V), (Fintype.card K ^ j - 1) := by
  rw [← dual_dim D,← dim_top]
  exact rank_product R _ (fun {_ _} h => count h) le_top

end Primal

end
end CommutingLifts.LieVertices.Relative
