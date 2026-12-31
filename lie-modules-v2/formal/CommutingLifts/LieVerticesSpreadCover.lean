module
public import CommutingLifts.LieVerticesSpreadLie
public import CommutingLifts.LieVerticesNormChangeResidue
public import CommutingLifts.LieVerticesDeflationSection
public import CommutingLifts.LieVerticesEulerSmith

/-!
# Every kernel inside a subgroup of a symmetric group satisfies integral norm coverage.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Norms NormChange IndFixed Deflation
namespace Spread

variable {n p : ℕ} [Fact p.Prime] {T : Type} [Group T] {H : Subgroup (Sn n)}
    (φ : H →* T) (hφ : Function.Surjective φ)

abbrev model (R : Type) [CommRing R] (H : Subgroup (Sn n)) := sub (lieRep R n) H
abbrev fixedSpace (R : Type) [CommRing R] (φ : H →* T) := invariants (model R H) φ
abbrev imageSpace (R : Type) [CommRing R] (φ : H →* T) := normSpace (model R H) φ
abbrev imageRep (R : Type) [CommRing R] (φ : H →* T) (hφ : Function.Surjective φ) :=
  normDeflate (model R H) φ hφ

theorem kernel_cover (hn : 1 ≤ n) : fixedSpace ℤ φ ≤ imageSpace ℤ φ := by
  let J := φ.ker.map H.subtype
  let e := Marks.flat φ.ker
  intro x hx
  have hy : x ∈ fixed (sub (lieRep ℤ n) J) := by
    intro j
    obtain ⟨g,rfl⟩ := e.surjective j
    exact hx g
  rw [(Euler.smith hn).1 J] at hy
  obtain ⟨y,hy⟩ := hy
  refine ⟨y,Eq.trans ?_ hy⟩
  rw [norm_apply,norm_apply]
  exact Equiv.sum_comp e.toEquiv (fun j : J => sub (lieRep ℤ n) J j y)

variable (R : Type) [CommRing R]

theorem model_move (H : Subgroup (Sn n)) (g : H) (x : integralLie n) :
    toLie R n (model ℤ H g x) = model R H g (toLie R n x) :=
  toLie_move R g.val x

theorem model_local (H : Subgroup (Sn n)) (g : H) (x : integralLie n) :
    localLie p n (model ℤ H g x) = model (Zp p) H g (localLie p n x) :=
  localLie_move p n g.val x

theorem integral_base (hn : 1 ≤ n) :
    IsBaseChange R (normMap φ (toLie R n) (model_move R H) (kernel_cover φ hn)) :=
  normMap_base φ _ _ _ (lie_base R hn)

end Spread

end LieVertices

end
end CommutingLifts
