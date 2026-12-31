module
public import CommutingLifts.LieVerticesGreenFrameTransfer
public import CommutingLifts.LieVerticesInducedCornerData

/-!
# External tensor products of rank-one trace certificates.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
open scoped TensorProduct
namespace Green

variable {K G V L T : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [Group L] [AddCommGroup T] [Module K T] [Fintype G]
    {ρ : Representation K G V}

namespace Frame

abbrev external (ρ : Representation K G V) (τ : Representation K L T) :
    Representation K (G × L) (V ⊗[K] T) :=
  Representation.tprod (ρ.comp (MonoidHom.fst G L)) (τ.comp (MonoidHom.snd G L))

variable {τ : Representation K L T}
omit [Fintype G] in
theorem external_apply (d : G × L) (v : V) (t : T) :
    external ρ τ d (v ⊗ₜ[K] t) = ρ d.1 v ⊗ₜ[K] τ d.2 t := by
  rw [external,Representation.tprod_apply,TensorProduct.map_tmul]
  rfl

def bilinear (f : Dual K V) (g : Dual K T) : Dual K (V ⊗[K] T) :=
  TensorProduct.lift (f.smulRight g)

theorem bilinear_apply (f : Dual K V) (g : Dual K T) (v : V) (t : T) :
    bilinear f g (v ⊗ₜ[K] t) = f v * g t := rfl

def tensor [Fintype L] (b : Frame ρ) (c : Frame τ) : Frame (external ρ τ) where
  v := b.v ⊗ₜ[K] c.v
  f := bilinear b.f c.f
  full x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add,add_smul,sum_add_distrib,hx,hy]
    | tmul v t =>
      rw [Fintype.sum_prod_type]
      calc
        _ = (∑ g, b.f (ρ g⁻¹ v) • ρ g b.v) ⊗ₜ[K]
            (∑ l, c.f (τ l⁻¹ t) • τ l c.v) := by
          rw [TensorProduct.sum_tmul]
          refine sum_congr rfl fun g _ => ?_
          rw [TensorProduct.tmul_sum]
          refine sum_congr rfl fun l _ => ?_
          rw [external_apply,external_apply,bilinear_apply,TensorProduct.smul_tmul_smul]
          rfl
        _ = _ := by rw [b.full,c.full]

end Frame
end Green

end LieVertices

end
end CommutingLifts
