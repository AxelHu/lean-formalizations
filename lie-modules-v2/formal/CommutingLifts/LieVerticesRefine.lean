module
public import CommutingLifts.LieVerticesHeadExists

/-!
# Refining an orthogonal family of idempotents and retaining a unique primitive index
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual.Decomposition

variable {A ι : Type} [Ring A] [Fintype ι] {x : A}

theorem unique_of_primitive (s : Decomposition x ι) (hx : Primitive x) (i : ι) :
    s.p i = x :=
  hx.minimal _ (s.inside i) (s.prim i).idem (s.prim i).nonzero

theorem injective (s : Decomposition x ι) : Function.Injective s.p := by
  intro i j he
  by_contra hn
  exact (s.prim i).nonzero (by
    have h := s.orthogonal i j hn
    rw [← he,(s.prim i).idem.eq] at h
    exact h)

theorem index_of_primitive (s : Decomposition x ι) (hx : Primitive x) :
    ∃! i, s.p i = x := by
  obtain ⟨i,_⟩ := exists_ne_zero_of_sum_ne_zero (s.total.symm ▸ hx.nonzero : ∑ i, s.p i ≠ 0)
  exact ⟨i,s.unique_of_primitive hx i,fun j e => s.injective
    (e.trans (s.unique_of_primitive hx i).symm)⟩

def flatten {κ : ι → Type} [∀ i, Fintype (κ i)] (e : ι → A) (s : ∀ i, Decomposition (e i) (κ i))
    (ho : ∀ i j, i ≠ j → e i * e j = 0) (hs : ∑ i, e i = 1) :
    Decomposition (1 : A) (Σ i, κ i) where
  p j := (s j.1).p j.2
  prim j := (s j.1).prim j.2
  orthogonal := by
    rintro ⟨i,j⟩ ⟨k,l⟩ hn
    by_cases h : i = k
    · subst k
      exact (s i).orthogonal j l (fun he => hn (by cases he; rfl))
    exact (s i).between (s k) (ho i k h) j l
  total := by
    rw [Fintype.sum_sigma]
    simpa only [(s _).total] using hs

end Actual.Decomposition

end LieVertices

end
end CommutingLifts
