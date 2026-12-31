module
public import CommutingLifts.LieVerticesCountingLabelled

/-!
# The actual centralizer and all labelled transporter fibres
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin Subgroup

variable {p b n : ℕ}

theorem relabel_self (f : Labelled p b n) (g : Sn n) :
    relabel f g = f ↔ g ∈ centralizer (f.val.range : Set (Sn n)) := by
  rw [relabel_iff,mem_centralizer_iff]
  constructor
  · rintro he _ ⟨u,rfl⟩
    exact (he u).symm
  · intro he u
    exact (he _ ⟨u,rfl⟩).symm

theorem labelled_fibre (hn : 1 ≤ n) (f h : Labelled p b n) :
    (univ.filter fun g : Sn n => relabel f g = h).card =
      Nat.card (centralizer (f.val.range : Set (Sn n))) := by
  obtain ⟨a,rfl⟩ := free_conjugate hn f h
  have he : relabel f 1 = f := (relabel_iff _ _ _).mpr (fun u => by simp)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_nbij' (a⁻¹ * ·) (a * ·) ?_ ?_ (fun g _ => mul_inv_cancel_left a g)
    (fun g _ => inv_mul_cancel_left a g)
  · intro g hg
    refine mem_filter.mpr ⟨mem_univ _, (relabel_self _ _).mp ?_⟩
    rw [relabel_mul,(mem_filter.mp hg).2,← relabel_mul,inv_mul_cancel,he]
  · intro g hg
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [relabel_mul,(relabel_self _ _).mpr (mem_filter.mp hg).2]

theorem centralizer_order [Fact p.Prime] (hn : 1 ≤ n) (f : Labelled p b n) :
    Nat.card (centralizer (f.val.range : Set (Sn n))) = centralOrder p n b := by
  let := letter_nonempty hn
  let : Finite (Labelled p b n) :=
    Finite.of_injective (fun k : Labelled p b n => (k.val : Coordinates p b → Sn n))
      (fun _ _ h => Subtype.ext (MonoidHom.ext (congrFun h)))
  let := Fintype.ofFinite (Labelled p b n)
  have hpos : 0 < actionCount p b (Sn n) (Letter n) :=
    Nat.card_pos_iff.mpr ⟨⟨f⟩,inferInstance⟩
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [symmetric_free_count hn f.property.supported f.property.level]
  have hm : Set.MapsTo (relabel f) ↑(univ : Finset (Sn n)) ↑(univ : Finset (Labelled p b n)) :=
    fun g _ => mem_univ (relabel f g)
  have h := card_eq_sum_card_fiberwise hm
  rw [sum_congr rfl (fun k _ => labelled_fibre hn f k),sum_const,smul_eq_mul,card_univ,
    card_univ,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,symmetric_card] at h
  exact h.symm

theorem labelled_order [Fact p.Prime] (hn : 1 ≤ n) (f h : Labelled p b n) :
    (univ.filter fun g : Sn n => relabel f g = h).card = centralOrder p n b := by
  rw [labelled_fibre hn,centralizer_order hn]

end
end CommutingLifts.LieVertices.Counting
