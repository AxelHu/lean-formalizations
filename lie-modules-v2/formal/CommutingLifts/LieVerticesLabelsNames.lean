module
public import CommutingLifts.LieVerticesLabelsCovers
public import CommutingLifts.LieVerticesGreenSolved

/-!
# A partition name for each occurrence, with exact fibres on the actual Lie module.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin Polytabloid
open Flags.Partition
open _root_.CommutingLifts.LieVertices.Small
open scoped Matrix
namespace Labels

variable {K ι : Type} [Field K] [Fintype ι] {n t : ℕ}
    {P : Subgroup (Sn n)} {d : Parts K (Sn n) (lie K n) ι}
    (p : ℕ) [Fact p.Prime] [CharP K p] (a : Catalogue.ListAt t P d)

local notation "R" => GroupRing K t
local notation "A" => GroupRing K n

theorem name_exists (x : d.Occurs P) : ∃! u : Shapes t p, Covers K u (a.label x.val) := by
  let : FiniteDimensional K ((lie K t) : Type) := lie_finite K t
  let : FiniteDimensional K (a.label x.val) := Module.Finite.of_injective
    ((a.label x.val).subtype.restrictScalars K) (Submodule.injective_subtype _)
  exact projective_shape (a.entry x).1 (a.entry x).2

def name (x : d.Occurs P) : Shapes t p := (name_exists p a x).exists.choose

theorem name_spec (x : d.Occurs P) : Covers K (name p a x) (a.label x.val) :=
  (name_exists p a x).exists.choose_spec

theorem name_iff (x : d.Occurs P) (u : Shapes t p)
    {T : Type} [AddCommGroup T] [Module (GroupRing K t) T] (h : Covers K u T) :
    name p a x = u ↔ Nonempty (a.label x.val ≃ₗ[R] T) := by
  constructor
  · rintro rfl
    exact covers_iso (a.entry x).1 (name_spec p a x) h
  · rintro ⟨e⟩
    exact iso_covers (name_spec p a x) h e

theorem same_name (x y : d.Occurs P) :
    name p a x = name p a y ↔ Nonempty (d.summand x.val ≃ₗ[A] d.summand y.val) :=
  (name_iff p a x _ (name_spec p a y)).trans (a.same x y)

def gram (t : ℕ) (u : Shapes t p) :=
  (((shape u).standardZᵀ * (shape u).standardZ).map (Int.castRingHom K))
def paired (t : ℕ) (u : Shapes t p) :=
  (((shape u).standardZᵀ * (shape u).integralW * (shape u).standardZ).map (Int.castRingHom K))

theorem name_rank (u : Shapes t p) :
    (gram (K := K) p t u).rank = finrank K (irreducible K u) ∧
    Fintype.card {i : d.Occurs P // name p a i = u} = (paired (K := K) p t u).rank := by
  obtain ⟨_,hg,T,_,hc,ht⟩ := (shape u).standard_integral_ranks p
    (rows_sorted u).antitone_get (regular u) a
  refine ⟨hg,Eq.trans ?_ ht⟩
  apply Fintype.card_congr
  exact (Equiv.refl _).subtypeEquiv fun i => name_iff p a i u (T := T) hc

end Labels

end LieVertices

end
end CommutingLifts
