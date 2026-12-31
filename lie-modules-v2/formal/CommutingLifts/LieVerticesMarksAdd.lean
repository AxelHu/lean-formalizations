module
public import CommutingLifts.LieVerticesMarksCorner

/-!
# Additivity of the local dimension without requiring a linear algebra comparison
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual

namespace Marks

variable {G M U K : Type} [Group G] [Fintype G] [Field K]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U] {P : Subgroup G}

/-- The intrinsic multiplicity at a subgroup of a group representation. -/
def Value (K : Type) [Field K] (P : Subgroup G) (M : Type) [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] (n : ℕ) :=
  Size (1 : Brauer P (End K M)) n

variable {m : ℕ} {Y : Type} [AddCommGroup Y] [Module K Y]

theorem value [FiniteDimensional K Y] (b : Brauer P (End K M) ≃+* End K Y)
    (h : finrank K Y = m) : Value K P M m := by
  simpa only [Value,map_one,h] using (matrix (K := K) (Y := Y)).map b.symm

theorem Value.identify (b : Brauer P (End K M) ≃+* End K Y)
    (h : Value K P M m) : finrank K Y = m := by
  have he := Size.map h b
  rw [map_one] at he
  exact he.dimension

theorem Value.change (h : Value K P M m) (e : M ≃ₗ[MonoidAlgebra K G] U) :
    Value K P U m := by
  have eq : (Source.usingIso e).projector = (1 : invariantRing G (End K U)) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply x
  have v := summand P (Source.usingIso e) h
  rwa [eq,map_one,map_one] at v

variable {ι : Type} [Fintype ι] (d : Parts K G M ι)

theorem add (a : ι → ℕ) (h : ∀ i, Value K P (d.summand i) (a i)) :
    Value K P M (∑ i, a i) := by
  let f := (br P).comp (restrict P (A := End K M))
  apply Size.total (fun i => f (d.p i)) a
  · intro i
    exact summand P (d.summandRet i) (h i)
  · intro i j ne
    rw [← map_mul,d.orthogonal i j ne,map_zero]
  · rw [← map_sum,d.total,map_one]

theorem additivity (b : Brauer P (End K M) ≃+* End K Y)
    (a : ι → ℕ) (h : ∀ i, Value K P (d.summand i) (a i)) :
    finrank K Y = ∑ i, a i := (add d a h).identify b

end Marks

end LieVertices

end
end CommutingLifts
