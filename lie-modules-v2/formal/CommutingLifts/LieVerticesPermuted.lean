module
public import CommutingLifts.LieVerticesEndosplit
public import CommutingLifts.LieVerticesRealize
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Coordinate transport on a permuted complex and on its fixed subcomplexes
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

/-- Only the simultaneous relabelling is needed on endomorphisms.
    A common sign line on the terms cancels out. -/
@[instance_reducible]
def action (G X K : Type) [Group G] [MulAction G X] [Fintype X] [DecidableEq X] [Field K] :
    MulSemiringAction G (Matrix X X K) where
  smul g x := Matrix.reindexRingEquiv K (toPerm g) x
  one_smul x := by
    ext i j
    change x ((1 : G)⁻¹ • i) ((1 : G)⁻¹ • j) = x i j
    rw [inv_one,one_smul,one_smul]
  mul_smul g h x := by
    ext i j
    change x ((g*h)⁻¹ • i) ((g*h)⁻¹ • j) =
      x (h⁻¹ • g⁻¹ • i) (h⁻¹ • g⁻¹ • j)
    rw [mul_inv_rev,mul_smul,mul_smul]
  smul_zero g := map_zero (Matrix.reindexRingEquiv K (toPerm (β := X) g))
  smul_add g := map_add (Matrix.reindexRingEquiv K (toPerm (β := X) g))
  smul_one g := map_one (Matrix.reindexRingEquiv K (toPerm (β := X) g))
  smul_mul g := map_mul (Matrix.reindexRingEquiv K (toPerm (β := X) g))

attribute [local instance] action

theorem entries (g : G) (x : M) (i j : X) : (g • x : M) (g • i) (g • j) = x i j := by
  change x (g⁻¹ • g • i) (g⁻¹ • g • j) = _
  rw [inv_smul_smul,inv_smul_smul]

theorem permutes (P : Subgroup G) : FixedMatrix.Permutes P X K :=
  fun g => entries g.val

theorem fixes {d : M} (hd : ∀ (g : G) i j, d (g • i) (g • j) = d i j) (g : G) :
    g • d = d := Matrix.ext fun i j => hd g⁻¹ i j

def perm (K : Type) [Field K] {X : Type} [DecidableEq X] (σ : X ≃ X) : Matrix X X K :=
  Matrix.of fun i j => if i = σ j then 1 else 0

theorem left_entry (σ : X ≃ X) (x : M) (i j : X) :
    (perm K σ * x) (σ i) j = x i j := by
  simp [Matrix.mul_apply,perm,ite_mul]

theorem right_entry (σ : X ≃ X) (x : M) (i j : X) :
    (x * perm K σ) i j = x i (σ j) := by
  simp [Matrix.mul_apply,perm,mul_ite]

theorem transported (σ : X ≃ X) {x y : M}
    (he : ∀ i j, y (σ i) (σ j) = x i j) :
    y * perm K σ = perm K σ * x := by
  ext i j
  obtain ⟨a,rfl⟩ := σ.surjective i
  rw [left_entry,right_entry,he]

def cyclePerm {d : M} (σ : X ≃ X) (h : ∀ i j, d (σ i) (σ j) = d i j) :
    cycles d := ⟨perm K σ,transported σ h⟩

variable {P : Subgroup G}

def localPerm (X : Type) [MulAction G X] (g : NormGroup P) :
    fixedPoints P X ≃ fixedPoints P X where
  toFun i := ⟨g.val • i.val,by
    simpa only [inv_inv] using translate_fixed (g := g.val⁻¹) (Subgroup.inv_mem _ g.property) i.property⟩
  invFun i := ⟨g.val⁻¹ • i.val,translate_fixed g.property i.property⟩
  left_inv i := Subtype.ext (inv_smul_smul g.val i.val)
  right_inv i := Subtype.ext (smul_inv_smul g.val i.val)

end FlagAction

end LieVertices

end
end CommutingLifts
