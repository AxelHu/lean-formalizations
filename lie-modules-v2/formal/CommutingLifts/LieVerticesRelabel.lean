module
public import CommutingLifts.LieVerticesFixedAction
public import Mathlib.RepresentationTheory.Basic

/-!
# Canonical homology representations for arbitrary relabelling groups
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


variable {d : Matrix X X K} {H : Type} [Group H]
    (σ : H →* Equiv.Perm X)
    (hσ : ∀ g i j, d (σ g i) (σ g j) = d i j)

def morphism : H →* cycles d where
  toFun g := cyclePerm (σ g) (hσ g)
  map_one' := by
    apply Subtype.ext
    change perm K (σ 1) = 1
    rw [map_one]
    ext i j
    by_cases he : i = j <;> simp [perm,Matrix.one_apply,he]
  map_mul' a b := by
    apply Subtype.ext
    change perm K (σ (a*b)) = perm K (σ a) * perm K (σ b)
    ext i j
    rw [right_entry,map_mul]
    rfl

def rho (sq : d*d = 0) : Representation K H (Homology (lin d)) :=
  (read sq (LinearEquiv.refl K _)).toMonoidHom.comp (morphism σ hσ)

variable (sq : d*d = 0) {A : Type} [AddCommGroup A] [Module K A]

theorem read_conjugate (b : Homology (lin d) ≃ₗ[K] A) (x : cycles d) :
    read sq b x = b.conjRingEquiv (read sq (LinearEquiv.refl K _) x) := by
  ext u
  obtain ⟨a,rfl⟩ := b.surjective u
  obtain ⟨v,rfl⟩ := (boundaries (lin d)).mkQ_surjective a
  rw [read_mk]
  change _ = b (read sq (LinearEquiv.refl K _) x (b.symm _))
  rw [b.symm_apply_apply]
  exact congrArg b (read_mk sq (LinearEquiv.refl K _) x v).symm

theorem rho_read (g : H) :
    read sq (rho σ hσ sq).asModuleEquiv.symm (cyclePerm (σ g) (hσ g)) =
      act K H (rho σ hσ sq).asModule g := by
  rw [read_conjugate]
  let r := rho σ hσ sq
  ext a
  change r.asModuleEquiv.symm (r g (r.asModuleEquiv a)) =
    MonoidAlgebra.of K H g • a
  rw [r.asModuleEquiv_symm_map_rho,r.asModuleEquiv.symm_apply_apply]

end FlagAction

end LieVertices

end
end CommutingLifts
