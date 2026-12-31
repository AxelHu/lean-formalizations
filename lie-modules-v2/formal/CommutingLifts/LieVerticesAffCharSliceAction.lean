module
public import CommutingLifts.LieVerticesAffCharHyperplane
public import CommutingLifts.LieVerticesAffCharEigenAction

/-!
# The induced affine action on the height-one slice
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

include he in
theorem on_quotient (v : V) :
    (hyperplane s χ p).mkQ (e v) = (hyperplane s χ p).mkQ v := by
  exact (lineBasis s χ hs h g hg).symm.injective (he v)

def sliceAction (hs : Function.Bijective s.move) (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1) (e : V ≃ₗ[ZMod p] V)
    (he : ∀ v, form s χ hs h g hg (e v) = form s χ hs h g hg v) :
    (standard (ZMod p) (hyperplane s χ p)).Change ⊥ := by
  let b := slice s χ hs h g hg
  refine ⟨b.trans (e.trans b.symm),?_,Submodule.map_bot _⟩
  intro z
  change (b.symm (e (b z))).1 = z.1
  rw [← slice_height s hs χ h g hg]
  change form s χ hs h g hg (b (b.symm (e (b z)))) = z.1
  rw [b.apply_symm_apply,he]
  exact slice_height s hs χ h g hg z

theorem slice_conjugacy (z : ZMod p × hyperplane s χ p) :
    slice s χ hs h g hg ((sliceAction s χ hs h g hg e he).e z) =
      e (slice s χ hs h g hg z) :=
  (slice s χ hs h g hg).apply_symm_apply _

/-- This is the actual action on the affine points, including its translation part. -/
theorem slice_on_points (u : hyperplane s χ p) :
    (points s χ hs h g hg ((sliceAction s χ hs h g hg e he).e (1,u)).2).val =
      e (points s χ hs h g hg u).val := by
  let d := sliceAction s χ hs h g hg e he
  have ht : (d.e (1,u)).1 = 1 := d.time (1,u)
  have hp : (1,(d.e (1,u)).2) = d.e (1,u) := Prod.ext ht.symm rfl
  exact (congrArg (slice s χ hs h g hg) hp).trans (slice_conjugacy s hs χ h g hg e he (1,u))

variable [Finite V]

theorem slice_transport (x : Affine.M p R (hyperplane s χ p)) :
    sliceHomology s χ hs h g hg ((sliceAction s χ hs h g hg e he).motion.pull R R x) =
      (symmetry e (preserved _ e (on_quotient s hs χ h g hg e he))).pull R R
        (sliceHomology s χ hs h g hg x) := by
  let b := slice s χ hs h g hg
  let d := sliceAction s χ hs h g hg e he
  let a := symmetry e (preserved _ e (on_quotient s hs χ h g hg e he))
  exact descend_action (π := b.toLinearMap) (U := ⊥) b.surjective
    (LinearMap.ker_eq_bot.mpr b.injective) (slice_plane s hs χ h g hg) d.motion a
    (fun x => congrArg toDual (change_comap b.toLinearMap d.e e
      (slice_conjugacy s hs χ h g hg e he) (ofDual x))) R x

end
end CommutingLifts.LieVertices.AffChar
