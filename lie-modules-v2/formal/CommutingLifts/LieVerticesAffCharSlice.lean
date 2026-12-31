module
public import CommutingLifts.LieVerticesAffCharLine
public import CommutingLifts.LieVerticesRelativeProject

/-!
# The affine hyperplane as the height-one slice in homogeneous coordinates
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

open Relative Primal
open scoped Relative.Affine

def assemble : (ZMod p × hyperplane s χ p) →ₗ[ZMod p] V :=
  ((LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p).smulRight (s.move g)).coprod
    (hyperplane s χ p).subtype

omit [IsDomain R] in
theorem assemble_at (z : ZMod p × hyperplane s χ p) :
    assemble s χ g z = z.1 • s.move g + z.2.val := rfl

theorem height_at (z : ZMod p × hyperplane s χ p) :
    form s χ hs h g hg (assemble s χ g z) = z.1 := by
  rw [assemble_at,map_add,map_smul,form_one,
    (form_zero s hs χ h g hg _).mpr z.2.property,add_zero,smul_eq_mul,mul_one]

def slice (hs : Function.Bijective s.move) (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1) : (ZMod p × hyperplane s χ p) ≃ₗ[ZMod p] V := by
  refine LinearEquiv.ofBijective (assemble s χ g) ⟨?_,?_⟩
  · intro x y he
    have h₁ := congrArg (form s χ hs h g hg) he
    rw [height_at,height_at] at h₁
    rw [assemble_at,assemble_at,h₁] at he
    exact Prod.ext h₁ (Subtype.ext (add_left_cancel he))
  · intro v
    let ℓ := form s χ hs h g hg
    have hv : v - ℓ v • s.move g ∈ hyperplane s χ p := by
      rw [← form_zero s hs χ h g hg,map_sub,map_smul,form_one,smul_eq_mul,mul_one]
      exact sub_self _
    exact ⟨(ℓ v,⟨_,hv⟩),add_sub_cancel _ _⟩

theorem slice_at (z : ZMod p × hyperplane s χ p) :
    slice s χ hs h g hg z = z.1 • s.move g + z.2.val := rfl

theorem slice_height (z : ZMod p × hyperplane s χ p) :
    form s χ hs h g hg (slice s χ hs h g hg z) = z.1 := height_at s hs χ h g hg z

theorem slice_plane :
    (hyperplane s χ p).comap (slice s χ hs h g hg).toLinearMap =
      (standard (ZMod p) (hyperplane s χ p)).plane := by
  ext z
  rw [Submodule.mem_comap,← form_zero s hs χ h g hg,LinearEquiv.coe_toLinearMap,slice_height]
  rfl

/-- The height-one points are parametrized by the kernel with origin at the chosen generator. -/
def points (hs : Function.Bijective s.move) (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1) :
    (hyperplane s χ p) ≃ {v : V // form s χ hs h g hg v = 1} where
  toFun u := ⟨slice s χ hs h g hg (1,u),slice_height s hs χ h g hg _⟩
  invFun v := ((slice s χ hs h g hg).symm v.val).2
  left_inv u := by simp
  right_inv v := by
    apply Subtype.ext
    let b := slice s χ hs h g hg
    change b (1,(b.symm v.val).2) = v.val
    have ht : (b.symm v.val).1 = 1 := by
      rw [← slice_height s hs χ h g hg]
      change form s χ hs h g hg (b (b.symm v.val)) = 1
      rw [b.apply_symm_apply]
      exact v.property
    have hp : (1,(b.symm v.val).2) = b.symm v.val := Prod.ext ht.symm rfl
    exact (congrArg b hp).trans (b.apply_symm_apply v.val)

end
end CommutingLifts.LieVertices.AffChar
