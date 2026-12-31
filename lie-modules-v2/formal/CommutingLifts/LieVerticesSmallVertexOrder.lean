module

public import CommutingLifts.LieVerticesSmallTrace
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Vertex orders without choosing representatives

A vertex of a primitive summand has order no larger than that of
any subgroup relative to which the summand is projective. This
follows by localization at the vertex and looking for a fixed
coset. In particular, a summand cannot occur at two different
positive ranks.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Actual Module MulAction

variable {G A : Type} [Group G] [Fintype G] [Ring A] [MulSemiringAction G A]
    {e : invariantRing G A} {P Q : Subgroup G}


theorem vertex_card_le (he : IsIdempotentElem e) (hp : AtVertex P e) (hq : Traced Q e) :
    Nat.card P ≤ Nat.card Q := by
  obtain ⟨q,hq⟩ : ∃ q : G ⧸ Q, q ∈ fixedPoints P (G ⧸ Q) := by
    by_contra! h
    exact hp.nonzero he (killed_transfer Q h hq)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  have hm (p : P) : g⁻¹ * p.val * g ∈ Q := by
    rw [mul_assoc]
    exact QuotientGroup.eq.mp (hq p).symm
  let f (p : P) : Q := ⟨_,hm p⟩
  exact Nat.card_le_card_of_injective f (fun x y h =>
    Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h))))

theorem vertex_card_eq (he : IsIdempotentElem e) (hp : AtVertex P e) (hq : AtVertex Q e) :
    Nat.card P = Nat.card Q :=
  le_antisymm (vertex_card_le he hp hq.1) (vertex_card_le he hq hp.1)

theorem trace_top (e : invariantRing G A) : Traced ⊤ e := by
  refine ⟨LieVertices.restrict ⊤ e,?_⟩
  apply Subtype.ext
  change ∑ q : G ⧸ (⊤ : Subgroup G), rep q • e.val = e.val
  have h : Fintype.card (G ⧸ (⊤ : Subgroup G)) = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨((1 : G) : G ⧸ (⊤ : Subgroup G)),?_⟩
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
  simp only [invariant,sum_const,card_univ,h,one_smul]

theorem exists_vertex [StablePowers A] (he : Primitive e) : ∃ P : Subgroup G, AtVertex P e := by
  let s : Set (Subgroup G) := {Q | Traced Q e}
  obtain ⟨P,hp,h⟩ := Set.exists_min_image s (fun Q => Nat.card Q) s.toFinite
    ⟨⊤,trace_top e⟩
  exact ⟨P,he.vertex_minimal.mpr
    ⟨hp,fun Q hq ht => (Subgroup.card_lt_of_lt hq).not_ge (h Q ht)⟩⟩

theorem vertex_of_order_min [StablePowers A] (he : Primitive e) (hp : AtVertex P e)
    (hq : Traced Q e) (hle : Nat.card Q ≤ Nat.card P) : AtVertex Q e := by
  refine he.vertex_minimal.mpr ⟨hq,fun R hr ht => ?_⟩
  exact (Subgroup.card_lt_of_lt hr).not_ge (hle.trans (vertex_card_le he.idem hp ht))

end
end CommutingLifts.LieVertices.Small
