module
public import CommutingLifts.LieVerticesAffCharNorm
public import CommutingLifts.LieVerticesAffCharSlice

/-!
# The actual affine lattice of the slice and transport to the kernel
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

def sliceHomology (hs : Function.Bijective s.move) (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1) :
    Affine.M p R (hyperplane s χ p) ≃ₗ[R] Primal.relative R (hyperplane s χ p) :=
  let b := slice s χ hs h g hg
  Primal.descend R (π := b.toLinearMap) b.surjective (LinearMap.ker_eq_bot.mpr b.injective)
    (slice_plane s hs χ h g hg)

/-- The eigenlattice in coordinates on the affine slice of height one. -/
def eigenSlice (hs : Function.Bijective s.move) (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1) :
    eig (Affine.rep p R s) χ ≃ₗ[R] Affine.M p R (hyperplane s χ p) :=
  (eigenRelative s χ hs h g hg).trans (sliceHomology s χ hs h g hg).symm

def identify (hs : Function.Bijective s.move) (h : Source.Elementary G p) :
    Affine.M p R (hyperplane s χ p) ≃ₗ[R] (kernelElementary h χ).lattice R :=
  let a := kernelElementary h χ
  letI := a.abelian
  letI := a.vector
  Affine.rename p R (Affine.reindex p (restricted s χ) a.action (restricted_regular s hs χ)
    (elementary_regular a) (MulEquiv.refl χ.ker))

def shiftEigen (hs : Function.Bijective s.move) (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1) :
    eig (Affine.rep p R s) χ ≃ₗ[R] (kernelElementary h χ).lattice R :=
  (eigenSlice s χ hs h g hg).trans (identify s χ hs h)

/-- The eigenlattice of the elementary affine source is the smaller affine lattice. -/
def eigen (h : Source.Elementary G p) (χ : G →* Rˣ) (g : G) (hg : χ g ≠ 1) :
    fixed (twist (h.translation R) χ) ≃ₗ[R] (kernelElementary h χ).lattice R :=
  letI := h.abelian
  letI := h.vector
  shiftEigen h.action χ (elementary_regular h) h g hg

end
end CommutingLifts.LieVertices.AffChar
