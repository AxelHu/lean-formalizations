module
public import CommutingLifts.LieVerticesRelabel

/-!
# Canonical permutation actions and the fixed-point homology representation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module Differential Actual

namespace FlagAction

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X] [Field K]

local notation "M" => Matrix X X K


attribute [local instance] action

variable {d : Matrix X X K} {P : Subgroup G} [Fintype G]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
    (hd : ∀ (g : G) i j, d (g • i) (g • j) = d i j) (sq : d*d = 0)

def localHom (P : Subgroup G) (X : Type) [MulAction G X] :
    NormGroup P →* Equiv.Perm (fixedPoints P X) where
  toFun := localPerm X
  map_one' := by
    ext x
    exact one_smul G x.val
  map_mul' g h := by
    ext x
    exact mul_smul g.val h.val x.val

def weylHom (P : Subgroup G) (X : Type) [MulAction G X] :
    Weyl P →* Equiv.Perm (fixedPoints P X) :=
  QuotientGroup.lift _ (localHom P X) (by
    intro g hg
    change localHom P X g = 1
    ext i
    exact i.property (⟨g.val,Subgroup.mem_subgroupOf.mp hg⟩ : P))

omit [Fintype X] [DecidableEq X] [Field K] [Fintype G] in
include hd in
theorem weyl_entries (g : Weyl P) (i j : fixedPoints P X) :
    restriction P d (weylHom P X g i) (weylHom P X g j) = restriction P d i j := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
  exact local_entries hd a i j

def outer : Representation K G (Homology (lin d)) :=
  rho (toPermHom G X) hd sq

def inner : Representation K (Weyl P) (Homology (lin (restriction P d))) :=
  rho (weylHom P X) (weyl_entries hd) (restricted_square hp hd sq)

open Cancellation

/-- No module identifications or auxiliary choices have to be supplied. -/
theorem homology_model {w : X → ℤ} (hw : ∀ (g : P) i, w (g • i) = w i)
    (step : Step w d) (loc : ∀ Q ≤ P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n) :
    Nonempty (Model K P (outer hd sq).asModule (inner hp hd sq).asModule) := by
  apply exists_model hp hd sq (inner hp hd sq).asModuleEquiv.symm _ hw step loc
    (outer hd sq).asModuleEquiv.symm
  · exact fun g => ⟨1,one_ne_zero,by
      rw [one_smul]
      exact rho_read (toPermHom G X) hd sq g⟩
  · exact fun g => ⟨1,one_ne_zero,by
      rw [one_smul]
      exact rho_read (weylHom P X) (weyl_entries hd) (restricted_square hp hd sq)
        (toWeyl P g)⟩

end FlagAction

end LieVertices

end
end CommutingLifts
