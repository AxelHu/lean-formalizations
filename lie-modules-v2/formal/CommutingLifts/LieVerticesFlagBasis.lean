module
public import CommutingLifts.LieVerticesFlagRule

/-!
# Concentration and coordinates for cellular flags without a purity condition
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {D : Type} [PartialOrder D] {l r : D}

namespace Rule

variable (a : Rule l r)

def Single (n : ℤ) := ∀ x, a.point x = none → rank x = n

abbrev cells := {x : Chain l r // a.point x = none}

variable {n : ℤ} (h : a.Single n) (K : Type) [Field K]

def matching (h : a.Single n) : Morse.Matching (fun x => -rank x)
    (coboundary K l r) (-n) where
  up := a.Upper
  low := a.mate
  inj := a.injective
  apart := a.apart
  lead x := by
    obtain ⟨i,_,_,hi⟩ := a.points x
    exact (incidence_ne K).mpr ⟨i,hi⟩
  height x := -(a.key x.val : ℤ)
  triangular x y he := by
    rcases a.tri x y ((incidence_ne K).mp he) with hxy|hxy
    · exact Or.inl hxy
    · exact Or.inr (neg_lt_neg (by exact_mod_cast hxy))
  degree x hx hx' := congrArg Neg.neg (h _ (a.none_of_free x hx hx'))

def select (h : a.Single n) :
    {x // (a.matching K h).Critical x} ≃ a.cells where
  toFun x := ⟨x.val,a.none_of_free x.val x.property.1 x.property.2⟩
  invFun x := ⟨x.val,a.free_of_none x.val x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype D]

include h in
theorem concentration :
    Cancellation.Concentrated (fun x => -rank x) (coboundary K l r) (-n) :=
  (a.matching K h).concentrated (homogeneous K) (square K _ _)

def coordinates (h : a.Single n) :
    Homology (FlagAction.lin (coboundary K l r)) ≃ₗ[K] (a.cells → K) :=
  ((a.matching K h).coords (homogeneous K) (square K _ _)).trans
    (LinearEquiv.funCongrLeft K K (a.select K h).symm)

theorem at_cell (x : LinearMap.ker (FlagAction.lin (coboundary K l r)))
    (hf : ∀ i, x.val (a.mate i) = 0) (i : a.cells) :
    a.coordinates K h ((boundaries _).mkQ x) i = x.val i.val :=
  (a.matching K h).coords_apply (homogeneous K) (square K _ _) x hf ((a.select K h).symm i)

end Rule
end Flags

end LieVertices

end
end CommutingLifts
