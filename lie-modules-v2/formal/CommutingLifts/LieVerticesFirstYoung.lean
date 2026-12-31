module
public import CommutingLifts.LieVerticesFirstAll
public import CommutingLifts.LieVerticesYoungComposition

/-!
# The Young and symmetric primary formulas under the square-free exponent criterion.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Smith Dynkin
namespace LieLattice

variable {n p : ℕ} {D : Type}

def youngFormula (a : D → ℕ) [Fintype D] (n q : ℕ) : ℕ :=
  ∑ j ∈ (Icc 1 n).filter (fun j => ∀ d, q^j ∣ a d),
    finrank ℤ (Young.freePiece ℤ Young.singleWeight
      (Young.ofCounts (fun d => a d / q^j)))

def young_of_exponent [Fintype D] [DecidableEq D] (hn : 1 ≤ n)
    (f : Letter n → D) (a : D → ℕ) (ha : ∀ d, #{i : Letter n | f i = d} = a d)
    (h : Squarefree (AddMonoid.exponent (GroupH (Norms.sub (lieRep ℤ n) (Young.subgroup f)) 1))) :
    GroupH (Norms.sub (lieRep ℤ n) (Young.subgroup f)) 1 ≃ₗ[ℤ] SumAt (youngFormula a n) :=
  first_all _ h _ fun q _ =>
    (jump (comp _ (cast_change (ZMod q) hn) (Young.subgroup f).subtype)
      (comp _ (cast_change ℚ hn) (Young.subgroup f).subtype)).trans
      (Young.composition_formula q hn f a ha)

def powerIndicator (n q : ℕ) : ℕ :=
  if ∃ j : ℕ, 0 < j ∧ n = q^j then 1 else 0

def symmetric_of_exponent (hn : 1 ≤ n)
    (h : Squarefree (AddMonoid.exponent (GroupH (lieRep ℤ n) 1))) :
    GroupH (lieRep ℤ n) 1 ≃ₗ[ℤ] SumAt (powerIndicator n) :=
  first_all _ h _ fun q _ =>
    (jump (cast_change (ZMod q) hn) (cast_change ℚ hn)).trans (Young.full_excess q hn)

end LieLattice

end LieVertices

end
end CommutingLifts
