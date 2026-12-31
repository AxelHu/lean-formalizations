module
public import CommutingLifts.LieVerticesAffCharLaw
public import CommutingLifts.LieVerticesAffCharAugRange
public import CommutingLifts.LieVerticesAffCharLine
public import CommutingLifts.LieVerticesAffCharKernel

/-!
# The nontrivial Fourier component on an actual affine translation group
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

open Relative Norms
open scoped TensorProduct Relative.Affine

variable [Finite V]

variable [Fintype G] [IsDomain R] [CharZero R] (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1)

open scoped Pointwise

omit [CharZero R] in
def lineCoords (hs : Function.Bijective s.move) (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1) :
    Affine.M p R (V ⧸ hyperplane s χ p) ≃ₗ[R]
      LinearMap.ker (Coordinates.total R (G ⧸ χ.ker) R) :=
  Affine.augmentationEquiv p R (quotientShift s χ) (quotient_regular s hs χ)
    (line_rank s hs χ h g hg)

/-- The augmentation coordinates on the actual kernel fixed module. -/
def chart (hs : Function.Bijective s.move) (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1) :
    Chart (Affine.rep p R s) χ (Primal.relative R (hyperplane s χ p)) := by
  let d := lineCoords s χ hs h g hg
  let e := toTensor (p := p) s χ hs
  refine { read := (Aug.read d).comp e.toLinearMap
           injective := (Aug.injective d).comp e.injective
           total := fun x => Aug.sum_read d (e x)
           lift := ?_
           action := ?_ }
  · intro u hu
    obtain ⟨x,hx⟩ := e.surjective (Aug.recover d u)
    exact ⟨x,by rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hx,Aug.read_recover d u hu]⟩
  · intro x z c
    change Aug.read d (toTensor s χ hs (act (Affine.rep p R s) χ x z)) c =
      Aug.read d (toTensor s χ hs z) ((x : G ⧸ χ.ker)⁻¹ * c)
    rw [toTensor_move]
    exact Aug.natural d _ LinearMap.id _ _
      (fun t => Affine.augmentation_move p R (quotientShift s χ) (quotient_regular s hs χ)
        (line_rank s hs χ h g hg) (x : G ⧸ χ.ker) t c) _

def eigenRelative (hs : Function.Bijective s.move) (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1) :
    eig (Affine.rep p R s) χ ≃ₗ[R] Primal.relative R (hyperplane s χ p) :=
  (chart s χ hs h g hg).eigen g hg

theorem eigenRelative_at (z : eig (Affine.rep p R s) χ) :
    eigenRelative s χ hs h g hg z =
      Aug.read (lineCoords s χ hs h g hg)
        (toTensor s χ hs (restrict (Affine.rep p R s) χ z)) 1 := rfl

include hs h hg in
theorem shift_norm_range :
    LinearMap.range (twist (Affine.rep p R s) χ).norm =
      (1 - (χ g : R)) • fixed (twist (Affine.rep p R s) χ) :=
  (chart s χ hs h g hg).norm_range h g hg (kernel_range s hs χ).le

end
end CommutingLifts.LieVertices.AffChar
