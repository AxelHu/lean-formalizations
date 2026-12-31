module
public import CommutingLifts.LieVerticesColumnCheck

/-!
# Soundness of a row of numerical data
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

open Dynkin

structure Entry where
  rows : List ℕ
  profile : Profile
  size : ℕ
  copies : ℕ
  missing : List Profile
  deriving DecidableEq

def Entry.Correct (K : Type) [Field K] (n : ℕ) (u : Entry) : Prop :=
  Adjacent.Depth (depth u.profile) n ∧ ∃ f : GroupRing K n →ₐ[K] Mat K u.size,
    IsSimpleModule (GroupRing K n) (Space f) ∧
    (f (omegaElement K n)).rank = u.copies ∧
    (f (alternatingElt K n u.profile)).rank = 1 ∧
    ∀ e ∈ u.missing, f (alternatingElt K n e) = 0

variable {α K : Type} [Field K] {d n : ℕ} {o : Ops α} {g : ℕ → α}

def absent [DecidableEq α] (o : Ops α) (d n : ℕ) (g : ℕ → α) (e : Profile) :=
  valid n e && decide (columns o d g e n = o.zero)

variable [DecidableEq α]

theorem certify (K : Type) [Field K] (n : ℕ) (u : Entry) (o : Ops α) (g : ℕ → α)
    (r : Realizes K o u.size) (s : Seed α) (q : Factors α)
    (hn : 1 ≤ n) (he : valid n u.profile = true)
    (hc : coxeter o u.size n g = true)
    (hs : s.test o u.size n g (columns o u.size g u.profile n) = true)
    (hq : q.test o u.size u.copies (ds o u.size g (n-1)) = true)
    (hz : u.missing.all (absent o u.size n g) = true) : u.Correct K n := by
  have hd := good he
  have hb := s.simple r hc _ (read_columns r hc hd).symm hs
  refine ⟨hd, algebra r hc, hb.1, exact_rank r hc q hn hq, hb.2, ?_⟩
  intro e em
  have hj := List.all_eq_true.mp hz _ em
  simp only [absent,Bool.and_eq_true,decide_eq_true_eq] at hj
  rw [← read_columns r hc (good hj.1),hj.2,r.zero]

end Packed

end LieVertices

end
end CommutingLifts
