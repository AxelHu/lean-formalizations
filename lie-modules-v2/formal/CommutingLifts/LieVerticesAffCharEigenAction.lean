module
public import CommutingLifts.LieVerticesAffCharAffine
public import CommutingLifts.LieVerticesAffCharTensorAction

/-!
# Pullback by the linear stabilizer on the actual character lattice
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

open Primal Stabilizer

variable (e : V ≃ₗ[ZMod p] V)
    (he : ∀ v, (hyperplane s χ p).mkQ (e v) = (hyperplane s χ p).mkQ v)

def kernelPull (hs : Function.Bijective s.move) (e : V ≃ₗ[ZMod p] V)
    (he : ∀ v, (hyperplane s χ p).mkQ (e v) = (hyperplane s χ p).mkQ v) :
    byKernel (Affine.rep p R s) χ →ₗ[R] byKernel (Affine.rep p R s) χ :=
  let i := toImage (p := p) s χ hs
  i.symm.toLinearMap.comp ((Affine.normSymmetry p R _ (ambient _ e he)).comp i.toLinearMap)

omit [Fintype G] in
theorem image_pull (x : byKernel (Affine.rep p R s) χ) :
    toImage s χ hs (kernelPull s χ hs e he x) =
      Affine.normSymmetry p R _ (ambient _ e he) (toImage s χ hs x) := by
  simp only [kernelPull,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

omit [Fintype G] in
theorem kernelPull_at (x : byKernel (Affine.rep p R s) χ) :
    (kernelPull s χ hs e he x).val = (ambient _ e he).motion.pull R R x.val := by
  rw [← toImage_at s hs χ (kernelPull _ _ _ _ _ x),image_pull,Affine.normSymmetry_apply,
    toImage_at]

theorem chart_pull (x : byKernel (Affine.rep p R s) χ) (c : G ⧸ χ.ker) :
    (chart s χ hs h g hg).read (kernelPull s χ hs e he x) c =
      (symmetry e (preserved _ e he)).pull R R ((chart s χ hs h g hg).read x c) := by
  let d := lineCoords s χ hs h g hg
  let U := hyperplane s χ p
  let j := (symmetry e (preserved _ e he)).pull R R
  change Aug.read d (Affine.normFactors p R U (toImage s χ hs (kernelPull s χ hs e he x))) c =
    j (Aug.read d (Affine.normFactors p R U (toImage s χ hs x)) c)
  rw [image_pull,tensor_action]
  exact Aug.natural d LinearMap.id j.toLinearMap c c (fun _ => rfl) _

def eigenPull (hs : Function.Bijective s.move) (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1) (e : V ≃ₗ[ZMod p] V)
    (he : ∀ v, (hyperplane s χ p).mkQ (e v) = (hyperplane s χ p).mkQ v) :
    eig (Affine.rep p R s) χ ≃ₗ[R] eig (Affine.rep p R s) χ :=
  let a := eigenRelative s χ hs h g hg
  a.trans (((symmetry e (preserved _ e he)).pull R R).trans a.symm)

theorem relative_equivariant (x : eig (Affine.rep p R s) χ) :
    eigenRelative s χ hs h g hg (eigenPull s χ hs h g hg e he x) =
      (symmetry e (preserved _ e he)).pull R R (eigenRelative s χ hs h g hg x) := by
  simp only [eigenPull,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

theorem eigenPull_at (x : eig (Affine.rep p R s) χ) :
    (eigenPull s χ hs h g hg e he x).val = (ambient _ e he).motion.pull R R x.val := by
  let d := chart s χ hs h g hg
  let y := eigenPull s χ hs h g hg e he x
  have hp : d.value y = (symmetry e (preserved _ e he)).pull R R (d.value x) :=
    relative_equivariant s hs χ h g hg e he x
  suffices hy : restrict (Affine.rep p R s) χ y =
      kernelPull s χ hs e he (restrict (Affine.rep p R s) χ x) from
    (congrArg (fun z : byKernel (Affine.rep p R s) χ => z.val) hy).trans
      (kernelPull_at s hs χ e he _)
  apply d.injective
  funext c
  rw [d.coordinates,hp]
  exact ((chart_pull s hs χ h g hg e he _ c).trans (by rw [d.coordinates,map_smul])).symm

end
end CommutingLifts.LieVertices.AffChar
