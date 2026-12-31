module
public import CommutingLifts.LieVerticesRelativeLast

/-!
# Which lower rows give invariant cycles, in all characteristics
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {D : P} {G : Type} [AddCommGroup G]

namespace Translations

variable [Fintype G] {p : ℕ} {m : Translations G E D}
    {A : Type} [AddCommGroup A] {f : List P → A}

variable [Fintype P]

omit [Fintype G] in
theorem embed_interior (h : Cut E H) (hd : Side E H D)
    (hf : Interior H (D ⊓ H) f) : Interior E D (portion H f) := by
  refine ⟨embed_on h hd hf.support,?_⟩
  intro a v b
  refine Eq.trans ?_ (hf.panel a v b)
  apply sum_congr rfl
  intro t _
  rw [portion]
  split
  · rfl
  next ht =>
    by_contra hn
    exact ht (hf.support (Ne.symm hn)).inside

theorem spread_interior (m : Translations G E D) (h : Cut E H) (hd : Side E H D)
    (hf : Interior H (D ⊓ H) f) : Interior E D (m.spread H f) := by
  refine ⟨m.spread_on h hd hf.support,?_⟩
  intro a v b
  unfold spread
  rw [sum_comm]
  apply sum_eq_zero
  intro u _
  simp only [send,List.map_append,List.map_cons]
  exact (Equiv.sum_comp (m.move u).perm.toEquiv
    (fun z => portion H f ((a.map (m.move u).perm) ++
      z :: (m.move u).perm v :: b.map (m.move u).perm))).trans
    ((embed_interior h hd hf).panel _ _ _)

theorem Fibres.fixed_condition (L : m.Fibres H p) (hf : Cycle E D f)
    (hc : m.Constant f) (a : List P) :
    p • lastFace (portion H f) a = 0 := by
  by_cases hi : Inside H a
  · exact (L.last_factor hf.support hc hi).symm.trans (hf.panel a [])
  · simp [lastFace,portion,inside_append,hi]

theorem Fibres.inflate (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    (hf : Interior H (D ⊓ H) f) (hp : ∀ a, p • lastFace f a = 0) :
    Cycle E D (m.spread H f) := by
  apply L.complete (m.spread_interior h hd hf) (m.spread_constant _ _)
  rw [L.down_up h hd hf.support]
  exact hp

theorem cycle_of_interior (hi : Interior E D f) (hf : ∀ a, lastFace f a = 0) :
    Cycle E D f := by
  refine ⟨hi.support,?_⟩
  intro a b
  cases b with
  | nil => exact hf a
  | cons v b => exact hi.panel a v b

theorem Fibres.fixed_cycle (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    (hf : Cycle E D f) (hc : m.Constant f)
    (hp : ∀ v : A, p • v = 0 → v = 0) :
    Cycle H (D ⊓ H) (portion H f) :=
  cycle_of_interior (h.slice_interior hd hf) (fun a => hp _ (L.fixed_condition hf hc a))

/-- In equal characteristic only the interior panels remain. -/
def partialTop (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (E D : P) :
    Submodule R (List P → A) where
  carrier := {f | Interior E D f}
  zero_mem' := ⟨fun _ hn => (hn rfl).elim,fun _ _ _ => by simp⟩
  add_mem' := by
    intro f g hf hg
    constructor
    · intro s hn
      by_cases h : f s = 0
      · exact hg.support (show g s ≠ 0 by simpa [h] using hn)
      exact hf.support h
    · intro a v b
      simp only [Pi.add_apply,sum_add_distrib,hf.panel,hg.panel,add_zero]
  smul_mem' := by
    intro r f hf
    constructor
    · intro s hn
      exact hf.support (show f s ≠ 0 from fun he => hn (by simp [he]))
    · intro a v b
      simp only [Pi.smul_apply,← smul_sum,hf.panel,smul_zero]

end Translations

end
end CommutingLifts.LieVertices.Relative
