module
public import CommutingLifts.LieVerticesCountingLaw

/-!
# Constant class factors in the fixed-coset formula
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Actual MulAction

variable {G X : Type} [Group G] [MulAction G X]
    {Q R V : Subgroup G} {p : ℕ}

theorem weyl_index (P : Subgroup G) :
    Nat.card (Weyl P) = P.relIndex (NormGroup P) := rfl

theorem weyl_mul_card (P : Subgroup G) :
    Nat.card (Weyl P) * Nat.card P = Nat.card (NormGroup P) := by
  have h := P.relIndex_mul_card (NormGroup P)
  rw [inf_eq_left.mpr (Subgroup.le_normalizer (H := P))] at h
  exact h

variable [Fintype G]

theorem Conjugate.normalizer (h : Conjugate Q R) :
    Nat.card (NormGroup R) = Nat.card (NormGroup Q) := by
  rw [← transporter_card h.symm,← transporter_card h]
  refine card_nbij' Inv.inv Inv.inv ?_ ?_ (fun g _ => inv_inv g) (fun g _ => inv_inv g)
  · intro g hg
    apply mem_transporter.mpr
    rw [← mem_transporter.mp hg,← move_mul, inv_mul_cancel,move_one]
  · intro g hg
    apply mem_transporter.mpr
    rw [← mem_transporter.mp hg,← move_mul, inv_mul_cancel,move_one]

theorem Conjugate.weyl (h : Conjugate Q R) :
    Nat.card (Weyl R) = Nat.card (Weyl Q) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := R))
  rw [weyl_mul_card,h.card,weyl_mul_card,h.normalizer]

def conjugatesAbove (Q V : Subgroup G) :=
  univ.filter (fun R : Subgroup G => V ≤ R ∧ Conjugate Q R)

theorem fixed_coset_product (hQ : Supported Q X p) (V : Subgroup G) :
    Nat.card (fixedPoints V (G ⧸ Q)) =
      Nat.card (Weyl Q) * (conjugatesAbove Q V).card := by
  rw [fixed_coset_count hQ V,← sum_filter]
  have he : (((family p G X).filter (V ≤ ·)).filter (Conjugate Q)) = conjugatesAbove Q V := by
    ext R
    simp only [mem_filter,mem_family,conjugatesAbove,mem_univ,true_and]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.supported hQ,h.1⟩,h.2⟩⟩
  rw [he,sum_congr rfl (fun R hR => (mem_filter.mp hR).2.2.weyl),
    sum_const,smul_eq_mul,mul_comm]

theorem Conjugate.fixed (h : Conjugate Q R) (hQ : Supported Q X p) (V : Subgroup G) :
    Nat.card (fixedPoints V (G ⧸ R)) = Nat.card (fixedPoints V (G ⧸ Q)) := by
  have he : conjugatesAbove R V = conjugatesAbove Q V := by
    ext U
    simp only [conjugatesAbove,mem_filter,mem_univ,true_and]
    exact and_congr_right (fun _ => ⟨h.trans,h.symm.trans⟩)
  rw [fixed_coset_product (h.supported hQ),fixed_coset_product hQ,h.weyl,he]

theorem next_iff [hp : Fact p.Prime] :
    Q ∈ nextLevel p X V ↔ Supported Q X p ∧ V < Q ∧ V.relIndex Q = p := by
  rw [mem_nextLevel]
  constructor
  · rintro ⟨hQ,hv,hc⟩
    have hm := V.relIndex_mul_card Q
    rw [inf_eq_left.mpr hv,hc] at hm
    have hi := Nat.eq_of_mul_eq_mul_right Nat.card_pos hm
    refine ⟨hQ,lt_of_le_of_ne hv ?_,hi⟩
    rintro rfl
    rw [Subgroup.relIndex_self] at hi
    exact hp.out.ne_one hi.symm
  · rintro ⟨hQ,hv,hi⟩
    have hm := V.relIndex_mul_card Q
    rw [inf_eq_left.mpr hv.le,hi] at hm
    exact ⟨hQ,hv.le,hm.symm⟩

end
end CommutingLifts.LieVertices.Counting
