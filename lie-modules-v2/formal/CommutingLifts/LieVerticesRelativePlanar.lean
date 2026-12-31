module
public import CommutingLifts.LieVerticesRelativeBadAtoms

/-!
# The residues off the distinguished hyperplane are cleared from low to high rank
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


variable [Fintype P]

theorem minimal_vertex {W : Set P} (hw : W.Nonempty) :
    ∃ x ∈ W, ∀ z ∈ W, dim x ≤ dim z := by
  let s := (Set.toFinite W).toFinset
  obtain ⟨v,hv⟩ := hw
  obtain ⟨x,hx,he⟩ := s.exists_min_image dim ⟨v,(Set.toFinite W).mem_toFinset.mpr hv⟩
  exact ⟨x,(Set.toFinite W).mem_toFinset.mp hx,fun z hz =>
    he z ((Set.toFinite W).mem_toFinset.mpr hz)⟩

theorem maximal_vertex {W : Set P} (hw : W.Nonempty) :
    ∃ x ∈ W, ∀ z ∈ W, dim z ≤ dim x := by
  let s := (Set.toFinite W).toFinset
  obtain ⟨v,hv⟩ := hw
  obtain ⟨x,hx,he⟩ := s.exists_max_image dim ⟨v,(Set.toFinite W).mem_toFinset.mpr hv⟩
  exact ⟨x,(Set.toFinite W).mem_toFinset.mp hx,fun z hz =>
    he z ((Set.toFinite W).mem_toFinset.mpr hz)⟩

theorem retract (h : Cut E H) (hb : b ≤ H) :
    Moves A n (region E Y b) (clipped E Y b H) (planar E Y b H) := by
  refine reduction ?_ ?_
  · exact fun _ hw => ⟨hw.1,Or.inl hw.2⟩
  intro W hw hs hn
  obtain ⟨x,hx,hm⟩ := minimal_vertex hn
  obtain ⟨h₀,h₁⟩ := hs hx.1
  have hout : ¬ x ≤ H := fun h => hx.2 ⟨h₀,h⟩
  have hsl := h.diff ⟨h₀.2.1,hout⟩
  have hg : b < x ⊓ H := by
    have := h₁.resolve_left hout
    exact (le_inf h₀.1.le hb).lt_of_ne fun he => by rw [← he] at hsl; omega
  have hv : x ⊓ H ∈ W := hw ⟨⟨hg,inf_le_right.trans h.le,
    bot_unique ((inf_le_inf_right _ inf_le_left).trans h₀.2.2.le)⟩,inf_le_right⟩
  refine ⟨x,hx,dominated (fun _ hz => (hs hz).1) hv
    (fun he => hout (he.le.trans inf_le_right)) ?_⟩
  intro a ha hh z hz
  rcases ha.comparable hh hz with hl|hl
  · exact Or.inr (inf_le_left.trans hl)
  rcases hl.eq_or_lt with he|ht
  · exact Or.inr (inf_le_left.trans he.ge)
  have hz' : z ∈ W := ha.2 z hz
  have hm' : z ∈ planar E Y b H := by
    by_contra hn
    exact (Geometry.mono ht).not_ge (hm z ⟨hz',hn⟩)
  exact Or.inl (le_inf hl hm'.2)

end Simplicial

end
end CommutingLifts.LieVertices.Relative
