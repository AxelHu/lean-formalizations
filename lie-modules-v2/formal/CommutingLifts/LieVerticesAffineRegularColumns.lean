module

public import CommutingLifts.LieVerticesAffineRegularAffine

/-!
# Reading the ordinary building at every complementary hyperplane
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}
variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

open Relative.Translations

/-- The ordinary building with the top endpoint written explicitly. At rank
zero this convention gives one copy of the coefficient ring. -/
abbrev B (R : Type) [CommRing R] (H : P) := partialTop R R H ⊥

abbrev Col (H z : P) := {u : P // Cut H u ∧ ¬z ≤ u}

theorem last_at (hf : Interior H ⊥ f) (a : List P) :
    lastFace f a = f (a ++ [H]) := by
  unfold lastFace
  apply sum_eq_single H
  · intro y _ hy
    exact Classical.byContradiction fun hn => hy ((hf.support hn).cone_end)
  · simp

def rear (u : P) (f : List P → A) (a : List P) :=
  if Relative.Inside u a then f a else 0

theorem rear_interior (h : Cut H u) (hf : ShortCycle H ⊥ f) :
    Interior u ⊥ (rear u f) := by
  have ok {s : List P} (hn : rear u f s ≠ 0) : Relative.Inside u s ∧ f s ≠ 0 := by
    by_cases hs : Relative.Inside u s
    · exact ⟨hs,by simpa [rear,hs] using hn⟩
    · simp [rear,hs] at hn
  constructor
  · intro s hn
    obtain ⟨hi,hn⟩ := ok hn
    have hs := hf.support hn
    exact ⟨hs.walk.restrict (hi.bound bot_le),by have := hs.length; have := h.gap; omega⟩
  · intro a y b
    by_cases hz : ∀ t, rear u f (a ++ t :: y :: b) = 0
    · exact sum_eq_zero (fun t _ => hz t)
    obtain ⟨t,ht⟩ := not_forall.mp hz
    obtain ⟨hi,hi'⟩ := inside_append.mp (ok ht).1
    have hi'' := (inside_cons.mp hi').2
    refine Eq.trans ?_ (hf.panel a (y::b))
    apply sum_congr rfl
    intro x _
    by_cases hx : f (a ++ x :: y :: b) = 0
    · simp [rear,hx]
    have hl := (walk_cons.mp (walk_insert.mp (hf.support hx).walk).2.2).1.le
    exact ite_eq_left (inside_append.mpr
      ⟨hi,inside_cons.mpr ⟨hl.trans (inside_cons.mp hi'').1,hi''⟩⟩)

variable (R : Type) [CommRing R]

def col (c : Col H z) : B R H →ₗ[R] B R c.val where
  toFun b := ⟨rear c.val (fun a => b.val (a ++ [H])),by
    have hb : Interior H ⊥ b.val := b.property
    rw [← show lastFace b.val = _ from funext (last_at hb)]
    exact rear_interior c.property.1 hb.last⟩
  map_add' _ _ := Subtype.ext (funext fun a => by
    by_cases ha : Relative.Inside c.val a <;> simp [rear,ha])
  map_smul' _ _ := Subtype.ext (funext fun a => by
    by_cases ha : Relative.Inside c.val a <;> simp [rear,ha])

theorem col_at (c : Col H z) (b : B R H) (ha : Relative.Inside c.val a) :
    (col R c b).val a = b.val (a ++ [H]) := ite_eq_left ha

omit [Fintype P] in
theorem step_atom (hz : dim z = 1) (hx : Step H ⊥ u x) (hu : ¬z ≤ u) (he : z ≤ x) :
    z ⊔ u = x := by
  have hm := Geometry.modular z u
  rw [atom_inf hz hu,Geometry.zero,hz] at hm
  exact dim_eq (sup_le he hx.le) (by have := hx.dim_eq; omega)

/-- Deleting the first vertex above the distinguished point leaves one
possible refill above it. The other refills have a longer avoiding prefix. -/
theorem seek (hz : dim z = 1) (hf : ShortCycle H ⊥ f)
    (hw : ∀ s, ¬z ≤ finish ⊥ s → f s = 0)
    (ha : ¬z ≤ finish ⊥ a) : f (a ++ b) = 0 := by
  induction b generalizing a with
  | nil => simpa using hw a ha
  | cons x b ih =>
    by_contra hn
    have hs := (walk_insert.mp (hf.support hn).walk).2.1
    have h' (v : P) (hn' : f (a ++ v :: b) ≠ 0) : z ≤ v := by
      by_contra hh
      have he := ih (a := a ++ [v]) (by simpa using hh)
      exact hn' (by simpa using he)
    have he := hf.panel a b
    rw [sum_eq_single x] at he
    · exact hn he
    · intro v _ hv
      by_contra hn'
      have ht := (walk_insert.mp (hf.support hn').walk).2.1
      exact hv ((step_atom hz ht ha (h' v hn')).symm.trans (step_atom hz hs ha (h' x hn)))
    · simp

theorem col_ext (hz : dim z = 1) (he : z ≤ H)
    {v : B R H} (hw : ∀ c : Col H z, col R c v = 0) : v = 0 := by
  have hd : 0 < dim H := by have := dim_le he; omega
  apply (coneBoundary R R hd).injective
  rw [map_zero]
  have hv : Interior H ⊥ v.val := v.property
  have h0 (s : List P) (hn : ¬z ≤ finish ⊥ s) : lastFace v.val s = 0 := by
    by_contra hn'
    have hs := hv.last.support hn'
    have hc : Cut H (finish ⊥ s) := ⟨hs.walk.end_le bot_le,
      by rw [hs.walk.level]; have := hs.length; omega⟩
    let c : Col H z := ⟨_,hc,hn⟩
    have hi : Relative.Inside c.val s := fun _ ht => (hs.walk.bounds ht).2
    exact hn' ((last_at hv s).trans ((col_at R c v hi).symm.trans
      (congrArg (fun u : B R c.val => u.val s) (hw c))))
  have hz' : ¬z ≤ finish ⊥ [] := fun hh => one_ne_zero
    (hz.symm.trans (dim_bot.mpr (le_bot_iff.mp hh)))
  exact Subtype.ext (funext fun s => seek (b := s) hz hv.last h0 hz')

end
end CommutingLifts.LieVertices.AffineRegular
