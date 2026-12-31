module
public import CommutingLifts.LieVerticesRelativeSimplices

/-!
# Every shorter simplex admits an insertion, in both relative buildings
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}


variable {k : ℕ}

theorem atom_step (hl : dim z = 1) (hn : ¬z ≤ x) :
    dim (x ⊔ z) = dim x + 1 := by
  have hm := Geometry.modular z x
  rw [atom_inf hl hn,Geometry.zero,hl,sup_comm] at hm
  omega

theorem Admitted.grow (hx : Admitted E Y k x)
    (hl : dim x + dim Y + k < dim E) :
    ∃ y, x < y ∧ Admitted E Y k y := by
  have he : dim (x ⊔ Y) = dim x + dim Y := by
    have ht := Geometry.modular x Y
    rw [hx.good,Geometry.zero] at ht
    omega
  have hn : ¬ E ≤ x ⊔ Y := fun h => by have := dim_le h; omega
  obtain ⟨z,hz,hr,hm⟩ := Geometry.atom hn
  have h₁ := atom_step hr (show ¬z ≤ x from fun h => hm (h.trans le_sup_left))
  have h₂ := atom_step hr hm
  have ht : (x ⊔ z) ⊔ Y = (x ⊔ Y) ⊔ z := by rw [sup_assoc,sup_comm z Y,← sup_assoc]
  have hg : (x ⊔ z) ⊓ Y = ⊥ := by
    apply dim_bot.mp
    have := Geometry.modular (x ⊔ z) Y
    rw [ht] at this
    omega
  exact ⟨x ⊔ z,le_sup_left.lt_of_ne (fun h => by rw [← h] at h₁; omega),
    sup_le hx.high hz,hg,by omega⟩

theorem intermediate (h : x < y) (gap : dim x + 1 < dim y) :
    ∃ z, x < z ∧ z < y := by
  obtain ⟨l,hl,hr,hn⟩ := Geometry.atom h.not_ge
  have hd := atom_step hr hn
  exact ⟨x ⊔ l,le_sup_left.lt_of_ne (fun he => by rw [← he] at hd; omega),
    (sup_le h.le hl).lt_of_ne (fun he => by rw [he] at hd; omega)⟩

theorem Simplex.extend (ha : Simplex E Y k x a) (hx : Admitted E Y k x)
    (hl : dim x + a.length + dim Y + k < dim E) :
    ∃ b, a.Sublist b ∧ Simplex E Y k x b ∧ b.length = a.length+1 := by
  induction a generalizing x with
  | nil =>
    obtain ⟨y,hy,hw⟩ := hx.grow (by simpa using hl)
    exact ⟨[y],List.Sublist.cons _ (List.Sublist.refl _),
      simplex_cons.mpr ⟨hy,hw,by simp,by simp,by simp⟩,rfl⟩
  | cons y a ih =>
    obtain ⟨hy,hw,hs⟩ := simplex_cons.mp ha
    have := Geometry.mono hy
    rw [List.length_cons] at hl
    by_cases hh : dim x + 1 < dim y
    · obtain ⟨z,hz,hz'⟩ := intermediate hy hh
      exact ⟨z::y::a,List.Sublist.cons _ (List.Sublist.refl _),simplex_cons.mpr
        ⟨hz,hw.lower hz'.le,simplex_cons.mpr ⟨hz',hw,hs⟩⟩,rfl⟩
    · obtain ⟨b,hb,hb',he⟩ := ih hs hw (by omega)
      exact ⟨y::b,hb.cons_cons _,simplex_cons.mpr ⟨hy,hw,hb'⟩,by simp [he]⟩

def Maximal (E Y : P) (k : ℕ) (a : List P) :=
  Simplex E Y k ⊥ a ∧ ∀ b, a.Sublist b → Simplex E Y k ⊥ b → a = b

theorem maximal_iff (hy : dim Y + k ≤ dim E) :
    Maximal E Y k a ↔ Simplex E Y k ⊥ a ∧ dim Y + a.length + k = dim E := by
  have h₀ : Admitted E Y k ⊥ := ⟨bot_le,by simp,by simpa [Geometry.zero] using hy⟩
  constructor
  · rintro ⟨ha,hm⟩
    refine ⟨ha,?_⟩
    have hb := ha.bound h₀
    rw [Geometry.zero] at hb
    by_contra hh
    obtain ⟨b,hs,ht,he⟩ := ha.extend h₀ (by rw [Geometry.zero]; omega)
    rw [← hm b hs ht] at he
    omega
  · rintro ⟨ha,he⟩
    refine ⟨ha,fun b hs ht => hs.eq_of_length_le ?_⟩
    have := ht.bound h₀
    rw [Geometry.zero] at this
    omega

theorem maximal_chamber (hy : Y ≤ E) : Maximal E Y 0 a ↔ Chamber E Y a := by
  rw [maximal_iff (by simpa using dim_le hy : dim Y + 0 ≤ dim E),chamber_iff_simplex,Nat.add_zero]

theorem maximal_short (hy : Y < E) : Maximal E Y 1 a ↔ Short E Y a := by
  rw [maximal_iff (Geometry.mono hy),short_iff_simplex]

end
end CommutingLifts.LieVertices.Relative
