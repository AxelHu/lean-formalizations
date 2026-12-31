module
public import CommutingLifts.LieVerticesRelativePlanar

/-!
# A cone receiving the hyperplane subcomplex without changing homology in the ambient complex
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

namespace Simplicial

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y b x o : P} {A : Type} [AddCommGroup A] {n : ℕ}


def bridge (E Y b H o : P) := {x | x ∈ region E Y b ∧ (x ≤ H ∨ o ≤ x)}

def cap (E Y b o : P) := {x | x ∈ region E Y b ∧ o ≤ x}

theorem across_mem (h : Cut E H) (hy : Y ≤ H) (ho : Point E H o)
    (hx : x ≤ H) (he : x ⊓ Y = ⊥) (hb : b ≤ x) : o ⊔ x ∈ cap E Y b o := by
  have ht : x < o ⊔ x :=
    le_sup_right.lt_of_ne fun he => ho.1.2 (le_sup_left.trans (he.ge.trans hx))
  have ha := h.lift ho.1 (ho.rise.2.le.trans bot_le) hx
  have hg : (o ⊔ x) ⊓ Y = ⊥ := by
    rw [← intersect_side _ hy,ha.2,he]
  exact ⟨⟨hb.trans_lt ht,ha.1.1,hg⟩,le_sup_left⟩

variable [Fintype P]

theorem to_cap (h : Cut E H) (hy : Y ≤ H) (ho : Point E H o) :
    Moves A n (region E Y b) (planar E Y b H) (cap E Y b o) := by
  have hs : planar E Y b H ⊆ bridge E Y b H o :=
    fun _ hx => ⟨hx.1,Or.inl hx.2⟩
  apply (Moves.include hs).trans
  refine reduction ?_ ?_
  · exact fun _ hw => ⟨hw.1,Or.inr hw.2⟩
  intro W hw hs hn
  obtain ⟨x,hx,hm⟩ := maximal_vertex hn
  obtain ⟨h₀,h₁⟩ := hs hx.1
  have hout : ¬ o ≤ x := fun h => hx.2 ⟨h₀,h⟩
  have hv := hw (across_mem h hy ho (h₁.resolve_right hout) h₀.2.2 h₀.1.le)
  refine ⟨x,hx,dominated (fun _ hz => (hs hz).1) hv
    (fun he => hout (le_sup_left.trans he.ge)) ?_⟩
  intro a ha hh z hz
  rcases ha.comparable hh hz with hl|hl
  · rcases hl.eq_or_lt with he|ht
    · exact Or.inl (he.ge.trans le_sup_right)
    have hz' : z ∈ W := ha.2 z hz
    have hm' : z ∈ cap E Y b o := by
      by_contra hn
      exact (Geometry.mono ht).not_ge (hm z ⟨hz',hn⟩)
    exact Or.inr (sup_le hm'.2 hl)
  exact Or.inl (hl.trans le_sup_right)

theorem cap_solved (h : Cut E H) (hy : Y ≤ H) (ho : Point E H o)
    (hb : b ≤ H) (hg : b ⊓ Y = ⊥) : Solves A n (cap E Y b o) := by
  intro f hf hd
  exact cone_fill hf hd (across_mem h hy ho hb hg le_rfl)
    (fun _ hz => Or.inr (sup_le hz.2 hz.1.1.le))

end Simplicial

end
end CommutingLifts.LieVertices.Relative
