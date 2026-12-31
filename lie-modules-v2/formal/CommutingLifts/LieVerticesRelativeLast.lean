module
public import CommutingLifts.LieVerticesRelativeOrbits

/-!
# The factor p in the face deleting the least affine flat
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

def lastFace (f : List P → A) (a : List P) := ∑ z : P, f (a ++ [z])

omit [Fintype P] in
theorem enters {u : G} (hi : Inside H (m.send u (a ++ [z]))) :
    u ∈ m.stabilizing H (finish ⊥ a) := by
  rw [send,List.map_append] at hi
  have ht := (inside_append.mp hi).1.bound (bot_le : (⊥ : P) ≤ H)
  have he := (m.move u).finish_map ⊥ a
  rw [map_bot] at he
  exact mem_filter.mpr ⟨mem_univ _,he.ge.trans ht⟩

omit [Fintype P] in
theorem Fibres.prefix (L : m.Fibres H p) (hw : Walk E D ⊥ a) (ha : Inside H a)
    {u : G} (hu : u ∈ m.stabilizing H (finish ⊥ a)) : m.send u a = a :=
  map_fixed fun _ hz => L.fixes _ (ha.bound bot_le) u hu _ (hw.bounds hz).2

theorem Fibres.last_factor (L : m.Fibres H p) (hf : OnFlags E D f)
    (hc : m.Constant f) (ha : Inside H a) :
    lastFace f a = p • lastFace (portion H f) a := by
  by_cases hm : ∀ t : P, f (a ++ [t]) = 0
  · simp [lastFace,portion,hm]
  obtain ⟨t,ht⟩ := not_forall.mp hm
  have htop := hf ht
  have hw := (walk_insert.mp htop.walk).1
  let s := m.stabilizing H (finish ⊥ a)
  have hs : s.card = p := by
    refine L.prior _ (ha.bound bot_le) (hw.end_good (by simp)) ?_
    have hd := htop.length
    rw [hw.level,Geometry.zero,zero_add]
    simp only [List.length_append,List.length_singleton] at hd
    omega
  have hg (z : P) : f (a ++ [z]) =
      ∑ u ∈ s, portion H f (m.send u (a ++ [z])) := by
    have h := congrFun (L.up_down hf hc) (a ++ [z])
    have he : portion H (portion H f) = portion H f := by
      funext t
      simp only [portion]
      split <;> rfl
    rw [spread,he] at h
    refine h.symm.trans ?_
    apply Eq.symm
    apply sum_subset (subset_univ s)
    intro u _ hne
    exact ite_eq_right (fun hi => hne (enters hi))
  have hu (u : G) (h : u ∈ s) :
      ∑ z : P, portion H f (m.send u (a ++ [z])) = lastFace (portion H f) a := by
    have he := L.prefix hw ha h
    simp only [send,List.map_append,List.map_singleton] at he ⊢
    rw [he]
    exact Equiv.sum_comp (m.move u).perm.toEquiv (fun z => portion H f (a ++ [z]))
  unfold lastFace
  rw [sum_congr rfl (fun z _ => hg z),sum_comm,sum_congr rfl hu,
    sum_const,hs]
  rfl

omit [Fintype G] in
theorem last_constant (m : Translations G E D) (hc : m.Constant f) (u : G) (a : List P) :
    lastFace f (m.send u a) = lastFace f a := by
  have he (z : P) : f (m.send u a ++ [(m.move u).perm z]) = f (a ++ [z]) := by
    simpa [send] using hc u (a ++ [z])
  rw [lastFace,lastFace,← Equiv.sum_comp (m.move u).perm.toEquiv
    (fun z => f (m.send u a ++ [z]))]
  exact sum_congr rfl (fun z _ => he z)

theorem Fibres.complete (L : m.Fibres H p) (hf : Interior E D f) (hc : m.Constant f)
    (hz : ∀ a, p • lastFace (portion H f) a = 0) : Cycle E D f := by
  refine ⟨hf.support,?_⟩
  intro a b
  cases b with
  | cons v b => exact hf.panel a v b
  | nil =>
    by_cases hm : ∀ t : P, f (a ++ [t]) = 0
    · exact sum_eq_zero (fun z _ => hm z)
    obtain ⟨t,ht⟩ := not_forall.mp hm
    obtain ⟨u,hu,_⟩ := L.full_flag (hf.support ht)
    rw [send,List.map_append] at hu
    have hi : Inside H (m.send u a) := (inside_append.mp hu).1
    exact (last_constant m hc u a).symm.trans
      ((L.last_factor hf.support hc hi).trans (hz _))

end Translations

end
end CommutingLifts.LieVertices.Relative
