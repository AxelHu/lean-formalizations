module
public import CommutingLifts.LieVerticesRelativeLinks

/-!
# The first step of the hyperplane filtration for lower-dimensional cycles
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


/-- A point of the relative complex above b. The test b < x is strict. -/
def region (E Y b : P) := {x | b < x ∧ x ≤ E ∧ x ⊓ Y = ⊥}

def clipped (E Y b H : P) :=
  {x | x ∈ region E Y b ∧ (x ≤ H ∨ dim b + 1 < dim x)}

def planar (E Y b H : P) := {x | x ∈ region E Y b ∧ x ≤ H}

theorem region_bot (hy : Y ≤ E) :
    flag (region E Y ⊥) = Simplex E Y 0 ⊥ := by
  funext a
  apply propext
  constructor
  · rintro ⟨hh,hw⟩
    refine ⟨hh,fun z hz => (hw z hz).1,?_⟩
    intro z hz
    obtain ⟨_,he,hz'⟩ := hw z hz
    refine ⟨he,hz',?_⟩
    have := Geometry.modular z Y
    rw [hz',Geometry.zero] at this
    have := dim_le (sup_le he hy)
    omega
  · intro h
    exact ⟨h.strict,fun z hz => ⟨h.above z hz,(h.valid z hz).high,(h.valid z hz).good⟩⟩

theorem room (hb : b ≤ E) (hy : Y ≤ E) (hg : b ⊓ Y = ⊥) (hl : dim b + dim Y < dim E) :
    ∃ H, Cut E H ∧ b ≤ H ∧ Y ≤ H := by
  have h : b ⊔ Y < E := by
    refine (sup_le hb hy).lt_of_ne ?_
    intro he
    have := Geometry.modular b Y
    rw [he,hg,Geometry.zero] at this
    omega
  obtain ⟨H,hH,he⟩ := cut_above h
  exact ⟨H,hH,le_sup_left.trans he,le_sup_right.trans he⟩

variable [Fintype P]

theorem skip_atoms (ih : ∀ x ∈ region E Y b, dim x = dim b + 1 → Solves A n (region E Y x))
    (H : P) : Moves A (n+1) (region E Y b) (region E Y b) (clipped E Y b H) := by
  refine reduction ?_ ?_
  · exact fun _ h => h.1
  rintro W hw hs ⟨x,hx,he⟩
  have ha := hs hx
  have hh : dim x = dim b + 1 := by
    have hv := Geometry.mono ha.1
    have hn : ¬ dim b + 1 < dim x := fun h => he ⟨ha,Or.inr h⟩
    omega
  have hu : W ∩ Set.Ioi x = region E Y x := by
    ext z
    constructor
    · rintro ⟨hz,ht⟩
      exact ⟨ht,(hs hz).2⟩
    · rintro ⟨ht,hz⟩
      exact ⟨hw ⟨⟨ha.1.trans ht,hz⟩,Or.inr (by rw [← hh]; exact Geometry.mono ht)⟩,ht⟩
  refine ⟨x,⟨hx,he⟩,remove_minimal hs hx ?_ (hu.symm ▸ ih x ha hh)⟩
  intro z hz ht
  have := Geometry.mono (hs hz).1
  have := Geometry.mono ht
  omega

end Simplicial

end
end CommutingLifts.LieVertices.Relative
