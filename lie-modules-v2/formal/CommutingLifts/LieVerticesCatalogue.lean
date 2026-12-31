module
public import CommutingLifts.LieVerticesOrbitSlice
public import CommutingLifts.LieVerticesLocalSlice
public import CommutingLifts.LieVerticesHeadExists

/-!
# A catalogue of actual smaller Lie summands and its Dynkin rank formula
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin
namespace Catalogue
open Flags.Partition
open _root_.CommutingLifts.LieVertices.Small
variable {K ι : Type} [Field K] [Fintype ι] {n p t : ℕ}
    {P : Subgroup (Sn n)} (d : Parts K (Sn n) (lie K n) ι)
local notation "R" => GroupRing K t
local notation "A" => GroupRing K n

structure ListAt (t : ℕ) (P : Subgroup (Sn n)) (d : Parts K (Sn n) (lie K n) ι) where
  idx : Type
  [finite : Fintype idx]
  small : Parts K (Sn t) (lie K t) idx
  via : small.Projects ≃ d.Occurs P
  label : ι → Submodule (GroupRing K t) (lie K t)
  agree : ∀ x : small.Projects, small.summand x.val = label (via x).val
  same : ∀ x y : d.Occurs P,
    Nonempty (label x.val ≃ₗ[GroupRing K t] label y.val) ↔
      Nonempty (d.summand x.val ≃ₗ[GroupRing K n] d.summand y.val)

attribute [instance] ListAt.finite

namespace ListAt
variable {d} (a : ListAt t P d)

theorem entry (x : d.Occurs P) :
    Indecomposable R (a.label x.val) ∧ Projective R (a.label x.val) := by
  obtain ⟨u,rfl⟩ := a.via.surjective x
  rw [← a.agree u]
  exact ⟨a.small.indecomp u.val,u.property⟩

theorem row (a : ListAt t P d) : Row K t (d.Occurs P) :=
  ⟨a.idx,a.finite,a.small,⟨a.via⟩⟩

def copies (T : Type) [AddCommGroup T] [Module R T] [Projective R T] :
    a.small.Copies T ≃ {x : d.Occurs P // Nonempty (a.label x.val ≃ₗ[R] T)} := by
  let e : {i : a.small.Projects // Nonempty (a.small.summand i.val ≃ₗ[R] T)} ≃ a.small.Copies T :=
    Equiv.subtypeSubtypeEquivSubtype (p := fun i => Projective R (a.small.summand i))
      (q := fun i => Nonempty (a.small.summand i ≃ₗ[R] T)) (fun ⟨f⟩ =>
      Projective.of_split f.toLinearMap f.symm.toLinearMap
        (LinearMap.ext fun x => f.symm_apply_apply x))
  refine e.symm.trans (a.via.subtypeEquiv ?_)
  intro x
  rw [← a.agree x]

theorem multiplicity {T D : Type} [AddCommGroup T] [Module K T] [Module R T]
    [IsScalarTower K R T] [AddCommGroup D] [Module K D] [Module R D] [IsScalarTower K R D]
    [IsSimpleModule R D] {f : T →ₗ[R] D} (hf : Head.Cover f)
    (split : ∀ h : End R D, ∃ a : K, ∀ y, h y = a • y) :
    Fintype.card {i : d.Occurs P // Nonempty (a.label i.val ≃ₗ[R] T)} =
      finrank K (Algebra.lsmul K K D (omegaElement K t)).range := by
  let : Projective R T := hf.projective
  rw [← Fintype.card_congr (a.copies T)]
  exact lie_multiplicity hf split a.small

end ListAt
end Catalogue

end LieVertices

end
end CommutingLifts
