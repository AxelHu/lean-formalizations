module
public import CommutingLifts.LieVerticesLabelsRows
public import CommutingLifts.LieVerticesStandardColumnsBasis

/-!
# All simple symmetric group modules over an arbitrary field of prime characteristic.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module Dynkin Polytabloid
namespace Labels

variable {n p : ℕ} (K : Type) [Field K] [Fact p.Prime] [CharP K p]
local notation "R" => GroupRing K n

abbrev irreducible (u : Shapes n p) := (shape u).SimpleQuot K

theorem simple (u : Shapes n p) : IsSimpleModule R (irreducible K u) :=
  (shape u).regular_simple K p (regular u)

theorem distinguish (u v : Shapes n p)
    (h : Nonempty (irreducible K u ≃ₗ[R] irreducible K v)) : u = v := by
  apply rows_injective
  by_contra he
  exact Tableau.list_distinct K p (rows_sum u) (rows_sum v) (rows_sorted u) (rows_sorted v)
    (rows_pos u) (rows_pos v) (regular u) he h

theorem classification (p n : ℕ) [Fact p.Prime] [CharP K p]
    (D : Type) [AddCommGroup D] [Module K D] [Module (GroupRing K n) D]
    [IsScalarTower K (GroupRing K n) D] [IsSimpleModule (GroupRing K n) D] :
    ∃! u : Shapes n p, Nonempty (D ≃ₗ[GroupRing K n] irreducible K u) := by
  let : ∀ u : Shapes n p, IsSimpleModule (GroupRing K n) (irreducible K u) := simple K
  let : ∀ u : Shapes n p, FiniteDimensional K (irreducible K u) :=
    fun u => simple_dim (n := n)
  let y := fun u : Shapes n p => irreducible K u
  have h := @exhaustive K _ n p _ _ D _ _ _ _ _ y
    (fun u => inferInstanceAs (AddCommGroup (irreducible K u)))
    (fun u => inferInstanceAs (Module K (irreducible K u)))
    (fun u => inferInstanceAs (Module (GroupRing K n) (irreducible K u)))
    (fun u => inferInstanceAs (IsScalarTower K (GroupRing K n) (irreducible K u)))
    (simple K) (fun u => simple_dim (n := n) (K := K) (D := irreducible K u))
    (distinguish (p := p) (n := n) K)
  exact h

end Labels

end LieVertices

end
end CommutingLifts
