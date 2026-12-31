module
public import CommutingLifts.LieVerticesRelativeGaps
public import CommutingLifts.LieVerticesRelativeTruncation

/-!
# Arbitrary relative simplices and truncation by the bottom ranks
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

/-- A vertex above the start and below the truncation threshold.
In the primal convention, k = 1 deletes the smallest dimension. -/
structure Admitted (E Y : P) (k : ℕ) (x : P) : Prop where
  high : x ≤ E
  good : x ⊓ Y = ⊥
  bound : dim x + dim Y + k ≤ dim E

structure Simplex (E Y : P) (k : ℕ) (x : P) (a : List P) : Prop where
  strict : a.Pairwise (· < ·)
  above : ∀ z ∈ a, x < z
  valid : ∀ z ∈ a, Admitted E Y k z

theorem simplex_cons : Simplex E Y k x (y::a) ↔
    x < y ∧ Admitted E Y k y ∧ Simplex E Y k y a := by
  constructor
  · intro h
    obtain ⟨hab,ha⟩ := List.pairwise_cons.mp h.strict
    exact ⟨h.above y (by simp),h.valid y (by simp),ha,hab,
      fun z hz => h.valid z (List.mem_cons_of_mem _ hz)⟩
  · rintro ⟨hx,hy,ha⟩
    refine ⟨List.pairwise_cons.mpr ⟨ha.above,ha.strict⟩,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hh
      · exact hx
      · exact hx.trans (ha.above z hh)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hh
      · exact hy
      · exact ha.valid z hh

theorem Admitted.lower (hy : Admitted E Y k y) (hx : x ≤ y) : Admitted E Y k x :=
  ⟨hx.trans hy.high,bot_unique ((inf_le_inf_right _ hx).trans hy.good.le),
    by have := dim_le hx; have := hy.bound; omega⟩

theorem Simplex.bound (h : Simplex E Y k x a) (hx : Admitted E Y k x) :
    dim x + a.length + dim Y + k ≤ dim E := by
  induction a generalizing x with
  | nil => simpa using hx.bound
  | cons y a ih =>
    obtain ⟨hy,hw,ha⟩ := simplex_cons.mp h
    have := ih ha hw
    have := Geometry.mono hy
    rw [List.length_cons]
    omega

theorem Simplex.saturated (h : Simplex E Y k x a)
    (he : dim x + a.length + dim Y + k = dim E) : Walk E Y x a := by
  induction a generalizing x with
  | nil => trivial
  | cons y a ih =>
    obtain ⟨hy,hw,ha⟩ := simplex_cons.mp h
    have := ha.bound hw
    have := Geometry.mono hy
    rw [List.length_cons] at he
    exact walk_cons.mpr ⟨⟨hy.le,by omega,hw.high,hw.good⟩,ih ha (by omega)⟩

theorem Walk.simplex (h : Walk E Y x a) (he : dim x + a.length + dim Y + k ≤ dim E) :
    Simplex E Y k x a := by
  induction a generalizing x with
  | nil => exact ⟨by simp,by simp,by simp⟩
  | cons y a ih =>
    obtain ⟨hs,ha⟩ := walk_cons.mp h
    have := hs.dim_eq
    rw [List.length_cons] at he
    have hne : x ≠ y := fun h => by subst y; omega
    exact simplex_cons.mpr ⟨hs.le.lt_of_ne hne,⟨hs.high,hs.good,by omega⟩,ih ha (by omega)⟩

theorem chamber_iff_simplex :
    Chamber E Y a ↔ Simplex E Y 0 ⊥ a ∧ dim Y + a.length = dim E := by
  constructor
  · intro h
    exact ⟨h.walk.simplex (by rw [Geometry.zero]; have := h.length; omega),h.length⟩
  · rintro ⟨h,he⟩
    exact ⟨h.saturated (by rw [Geometry.zero]; omega),he⟩

theorem short_iff_simplex :
    Short E Y a ↔ Simplex E Y 1 ⊥ a ∧ dim Y + a.length + 1 = dim E := by
  constructor
  · intro h
    exact ⟨h.walk.simplex (by rw [Geometry.zero]; have := h.length; omega),h.length⟩
  · rintro ⟨h,he⟩
    exact ⟨h.saturated (by rw [Geometry.zero]; omega),he⟩

end
end CommutingLifts.LieVertices.Relative
