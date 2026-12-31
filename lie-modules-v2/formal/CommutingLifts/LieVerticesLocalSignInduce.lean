module
public import CommutingLifts.LieVerticesShapiro
public import CommutingLifts.LieVerticesGreenChart

/-!
# Permutation of fibres as induction from the actual stabilizer
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Equiv
namespace Green.Chart

variable {G I D V K : Type} [Group G] [Group D] [Field K] [AddCommGroup V] [Module K V]
    (c : Chart G I D) (χ : D →* K) (ρ : Representation K D V)

def weighted : Representation K D V where
  toFun d := χ d • ρ d
  map_one' := by simp
  map_mul' d e := by
    rw [map_mul,map_mul]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.smul_apply,mul_apply_eq_comp,map_smul,mul_smul]
    exact smul_comm _ _ _

def fibre : Representation K c.inc.range V :=
  (weighted χ ρ).comp (c.pr.comp c.inc.range.subtype)

theorem fibre_apply (h : c.inc.range) (v : V) :
    c.fibre χ ρ h v = χ (c.pr h.val) • ρ (c.pr h.val) v := rfl

theorem orbit_const (h : c.inc.range) (g : G) :
    (c.e ((h.val*g)⁻¹)).1 = (c.e g⁻¹).1 := by
  obtain ⟨d,hd⟩ := h.property
  rw [mul_inv_rev,← hd,← map_inv,c.right]

def toFibre : (I → V) →ₗ[K] Norms.induced (c.fibre χ ρ) where
  toFun x := ⟨fun g => weighted χ ρ (c.pr g) (x (c.e g⁻¹).1),by
    intro h g
    change weighted χ ρ (c.pr (h.val*g)) (x (c.e (h.val*g)⁻¹).1) =
      weighted χ ρ (c.pr h.val) _
    rw [orbit_const,map_mul,map_mul,mul_apply_eq_comp]⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    funext g
    exact map_add (weighted χ ρ (c.pr g)) _ _
  map_smul' := by
    intro a x
    apply Subtype.ext
    funext g
    exact map_smul (weighted χ ρ (c.pr g)) _ _

def fromFibre : Norms.induced (c.fibre χ ρ) →ₗ[K] (I → V) where
  toFun f i := f.val (c.e.symm (i,1))⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem recover_point (g : G) :
    c.inc (c.pr g) * (c.e.symm ((c.e g⁻¹).1,1))⁻¹ = g := by
  apply inv_injective
  apply c.e.injective
  rw [mul_inv_rev,inv_inv,← map_inv,c.right,Equiv.apply_symm_apply]
  exact Prod.ext rfl (by rw [c.at_pr,map_inv c.pr]; exact one_mul _)

theorem to_from (f : Norms.induced (c.fibre χ ρ)) :
    c.toFibre χ ρ (c.fromFibre χ ρ f) = f := by
  apply Subtype.ext
  funext g
  let h : c.inc.range := ⟨_,c.pr g,rfl⟩
  have eq := f.property h (c.e.symm ((c.e g⁻¹).1,1))⁻¹
  change f.val (c.inc (c.pr g) * _) =
    weighted χ ρ (c.pr (c.inc (c.pr g))) _ at eq
  rw [recover_point,split] at eq
  exact eq.symm

theorem from_to (x : I → V) : c.fromFibre χ ρ (c.toFibre χ ρ x) = x := by
  funext i
  change weighted χ ρ (c.pr (c.e.symm (i,1))⁻¹) (x (c.e ((c.e.symm (i,1))⁻¹)⁻¹).1) = _
  rw [inv_inv,Equiv.apply_symm_apply,map_inv,c.back,inv_one,map_one]
  rfl

def inducedEquiv : (I → V) ≃ₗ[K] Norms.induced (c.fibre χ ρ) :=
  LinearEquiv.ofLinearMap (c.toFibre χ ρ) (c.fromFibre χ ρ)
    (LinearMap.ext (c.to_from χ ρ)) (LinearMap.ext (c.from_to χ ρ))

theorem induced_move (g : G) (x : I → V) :
    c.inducedEquiv χ ρ (c.move χ ρ g x) =
      Norms.act (c.fibre χ ρ) g (c.inducedEquiv χ ρ x) := by
  apply Subtype.ext
  funext y
  change weighted χ ρ (c.pr y) (weighted χ ρ (c.pr g) (x (c.perm g⁻¹ (c.e y⁻¹).1))) =
    weighted χ ρ (c.pr (y*g)) (x (c.e (y*g)⁻¹).1)
  rw [mul_inv_rev,c.left,map_mul,map_mul,mul_apply_eq_comp]

end Green.Chart

end LieVertices

end
end CommutingLifts
