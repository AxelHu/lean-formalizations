module
public import CommutingLifts.LieVerticesFibreParts
public import CommutingLifts.LieVerticesProjectIndex
public import CommutingLifts.LieVerticesPairQuotient

/-!
# Reduction of a local induced ideal, followed by projection to the original vertex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Fibre
namespace Section

open MonoidAlgebra Module Submodule

variable {K G H : Type} [Field K] [Group G] [Group H] (s : Section G H)

local notation "A" => MonoidAlgebra K G
local notation "R" => MonoidAlgebra K H

local notation "I" => Submodule.span (MonoidAlgebra K H)
local notation "J" => Submodule.span (MonoidAlgebra K G)

variable (w : MonoidAlgebra K H)

open Actual

variable {ι : Type} [Fintype ι] [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p]
    (h : s.Elementary p) (d : Parts K G (Submodule.span (MonoidAlgebra K G) {s.up K w}) ι)

variable [Fintype H]

def projects : (s.project w h d).Projects ≃ d.Projects where
  toFun j := ⟨j.val,(s.project_projective w h d _).mp j.property⟩
  invFun i := ⟨i.val,(s.project_projective w h d _).mpr i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl


end Section
end Fibre

namespace Actual.Model

open Module

variable {K G M H ι : Type} [Field K] [Group G] [Fintype G] {P : Subgroup G}
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [Fintype ι]
    [Group H] [Fintype H] [Fintype (Weyl P)]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (q : Fibre.Section (Weyl P) H) (hq : q.Elementary p) (w : MonoidAlgebra K H)

local notation "R" => MonoidAlgebra K H

variable (c : Model K P M (Submodule.span (MonoidAlgebra K (Weyl P)) {q.up K w}))
    (d : Parts K G M ι) {κ : ι → Type} [∀ i, Fintype (κ i)]
    (s : ∀ i, Decomposition (localize P (d.p i)) (κ i))
    [StablePowers (Module.End K M)]

def small : Parts K H (Submodule.span R {w}) (Σ i, κ i) :=
  q.project w hq (c.actualParts d s)

def descent : (small q hq w c d s).Projects ≃ d.Occurs P :=
  (q.projects w hq (c.actualParts d s)).trans (c.occurrences d s)

theorem descent_fst (x : (small q hq w c d s).Projects) :
    (descent q hq w c d s x).val = x.val.1 := rfl

theorem descent_same (x y : (small q hq w c d s).Projects) :
    Nonempty ((small q hq w c d s).summand x.val ≃ₗ[R] (small q hq w c d s).summand y.val) ↔
    Nonempty (d.summand (descent q hq w c d s x).val ≃ₗ[MonoidAlgebra K G]
      d.summand (descent q hq w c d s y).val) :=
  (q.project_same w hq (c.actualParts d s) x.val y.val).trans
    (c.same_occurrence d s (q.projects w hq _ x) (q.projects w hq _ y))

end Actual.Model

end LieVertices

end
end CommutingLifts
