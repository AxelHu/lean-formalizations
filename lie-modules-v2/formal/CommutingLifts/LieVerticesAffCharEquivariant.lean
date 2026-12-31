module
public import CommutingLifts.LieVerticesAffCharSliceAction

/-!
# Equivariance for the full linear stabilizer of the chosen form
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffChar
noncomputable section

open Finset
open scoped Classical

open Module
open scoped Flags.Flat.Shift

variable {G V R : Type} [Group G] [AddCommGroup V] [CommRing R] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] (s : Flags.Flat.Shift G V) (hs : Function.Bijective s.move)
    (χ : G →* Rˣ)

variable [IsDomain R] (h : Source.Elementary G p) (g : G) (hg : χ g ≠ 1)

open Relative Primal Stabilizer OrderDual
open scoped Relative.Affine

variable (e : V ≃ₗ[ZMod p] V)
    (he : ∀ v, form s χ hs h g hg (e v) = form s χ hs h g hg v)

variable [Finite V]

omit [IsDomain R] in
theorem pull_rename (U : Submodule (ZMod p) V) (hu : ∀ v, U.mkQ (e v) = U.mkQ v)
    (x : Affine.M p R V) :
    (ambient U e hu).motion.pull R R x = Affine.rename p R e.symm x := by
  apply Subtype.ext
  funext a
  change x.val (a.map (ambient U e hu).motion.perm) =
    x.val (a.map (fun z => toDual ((ofDual z).comap (Affine.liftMap p e.symm.toLinearMap))))
  apply congrArg x.val
  apply List.map_congr_left
  intro z _
  apply congrArg toDual
  change (ofDual z).map (ambient U e hu).e.toLinearMap =
    (ofDual z).comap (Affine.liftMap p e.symm.toLinearMap)
  ext y
  rw [Submodule.mem_map_equiv,Submodule.mem_comap]
  rfl

omit [Finite V] in
include he in
theorem inverse_form (v : V) :
    form s χ hs h g hg (e.symm v) = form s χ hs h g hg v := by
  rw [← he (e.symm v),e.apply_symm_apply]

variable [Fintype G] [CharZero R]

theorem slice_equivariant (x : eig (Affine.rep p R s) χ) :
    eigenSlice s χ hs h g hg
      (eigenPull s χ hs h g hg e (on_quotient s hs χ h g hg e he) x) =
        (sliceAction s χ hs h g hg e he).motion.pull R R (eigenSlice s χ hs h g hg x) := by
  apply (sliceHomology s χ hs h g hg).injective
  rw [slice_transport]
  simp only [eigenSlice,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,relative_equivariant]

/-- Covariant relabelling of affine cycles restricts to the character lattice.
In slice coordinates it is pullback by the inverse transformation of the affine points. -/
theorem stabilizer_equivariant :
    ∃ l : eig (Affine.rep p R s) χ ≃ₗ[R] eig (Affine.rep p R s) χ,
      (∀ x, (l x).val = Affine.rename p R e x.val) ∧
      (∀ x, eigenSlice s χ hs h g hg (l x) =
        (sliceAction s χ hs h g hg e.symm (inverse_form s hs χ h g hg e he)).motion.pull R R
          (eigenSlice s χ hs h g hg x)) := by
  let h' := inverse_form s hs χ h g hg e he
  let hq := on_quotient s hs χ h g hg e.symm h'
  refine ⟨eigenPull s χ hs h g hg e.symm hq,?_,slice_equivariant s hs χ h g hg e.symm h'⟩
  intro x
  rw [eigenPull_at,pull_rename,LinearEquiv.symm_symm]

end
end CommutingLifts.LieVertices.AffChar
