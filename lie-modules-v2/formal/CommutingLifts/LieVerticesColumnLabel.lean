module
public import CommutingLifts.LieVerticesColumnCapacity

/-!
# Detecting the possible labels of a checked simple module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

open Dynkin Labels Module

variable {K : Type} [Field K] {n p : ℕ}

theorem mul_congr {A U V : Type} [Ring A] [AddCommGroup U] [AddCommGroup V]
    [Module A U] [Module A V] (K : Type) [Field K] [Algebra K A] [Module K U] [Module K V]
    [IsScalarTower K A U] [IsScalarTower K A V] (f : U ≃ₗ[A] V) (a : A) :
    finrank K (Algebra.lsmul K K U a).range = finrank K (Algebra.lsmul K K V a).range := by
  refine ((f.restrictScalars K).ofSubmodules _ _ ?_).finrank_eq
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨_, ⟨u,rfl⟩, rfl⟩
    exact ⟨f u,(map_smul f a u).symm⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨u,rfl⟩ := f.surjective v
    exact ⟨a • u, ⟨u,rfl⟩, map_smul f a u⟩

def count (K : Type) [Field K] (μ : Shapes n p) :=
  finrank K (Algebra.lsmul K K (irreducible K μ) (omegaElement K n)).range

def marked (K : Type) [Field K] (μ : Shapes n p) (e : Profile) :=
  ∃ v : irreducible K μ, alternatingElt K n e • v ≠ 0

structure Known (K : Type) [Field K] (u : Entry) (μ : Shapes n p) : Prop where
  dim : finrank K (irreducible K μ) = u.size
  mult : count K μ = u.copies
  on : marked K μ u.profile
  off : ∀ e ∈ u.missing, ¬ marked K μ e
  shape : possible n u.profile (rows μ) = true

theorem Entry.labels (p : ℕ) [Fact p.Prime] [CharP K p] {u : Entry}
    (h : u.Correct K n) : ∃ μ : Shapes n p, Known K u μ := by
  obtain ⟨hd,f,hs,hw,ha,hz⟩ := h
  obtain ⟨μ,⟨E⟩,_⟩ := classification K p n (Space f)
  obtain ⟨x,hx⟩ := nonzero f ha
  have he : alternatingElt K n u.profile • E x ≠ 0 := by
    rw [← map_smul]
    exact fun hz => hx (E.injective (hz.trans (map_zero E).symm))
  refine ⟨μ, ⟨(E.restrictScalars K).finrank_eq.symm.trans (dim f),
    (mul_congr K E _).symm.trans ((rank f _).trans hw), ⟨_,he⟩, ?_,
    possible_of_marker (rows_sum μ) hd he⟩⟩
  rintro e em ⟨v,hv⟩
  obtain ⟨w,rfl⟩ := E.surjective v
  exact hv (by rw [← map_smul,vanish (hz e em),map_zero])

def distinct (u v : Entry) : Bool :=
  decide (u.size ≠ v.size ∨ u.copies ≠ v.copies ∨ v.profile ∈ u.missing)

theorem Known.separate {μ ν : Shapes n p} {u v : Entry}
    (hu : Known K u μ) (hv : Known K v ν) (h : distinct u v = true) : rows μ ≠ rows ν := by
  intro hrow
  obtain rfl := rows_injective hrow
  rcases of_decide_eq_true h with h|h|h
  · exact h (hu.dim.symm.trans hv.dim)
  · exact h (hu.mult.symm.trans hv.mult)
  · exact hu.off _ h hv.on

end Packed

end LieVertices

end
end CommutingLifts
