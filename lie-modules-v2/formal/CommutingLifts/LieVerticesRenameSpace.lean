module
public import CommutingLifts.LieVerticesWeylBasis

/-!
# Transporting the lower factor by a relabelling of the orbit set
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin MulAction Equiv
namespace Flags.Partition.Normal
open scoped Symmetry TensorProduct
variable {X T : Type} (K : Type) [Field K] (e : X ≃ T)

def rename : Setoid X ≃o Setoid T where
  toFun := Setoid.comap e.symm
  invFun := Setoid.comap e
  left_inv r := Setoid.ext fun x y => by
    change r (e.symm (e x)) (e.symm (e y)) ↔ _
    rw [e.symm_apply_apply,e.symm_apply_apply]
  right_inv r := Setoid.ext fun x y => by
    change r (e (e.symm x)) (e (e.symm y)) ↔ _
    rw [e.apply_symm_apply,e.apply_symm_apply]
  map_rel_iff' := by
    intro r s
    refine ⟨?_,fun h _ _ q => h q⟩
    intro h x y he
    have hv : r (e.symm (e x)) (e.symm (e y)) := by simpa using he
    have hu : s (e.symm (e x)) (e.symm (e y)) := h (x := e x) (y := e y) hv
    simpa using hu

theorem intertwine_rename (g : Perm X) (r : Setoid X) :
    translate (e.permCongrHom g) (rename e r) = rename e (translate g r) := by
  apply Setoid.ext
  intro x y
  rw [show translate (e.permCongrHom g) (rename e r) =
      Setoid.comap ((e.permCongrHom g)⁻¹ • ·) (rename e r) from rfl,← map_inv]
  change r (e.symm (e (g⁻¹ (e.symm x)))) (e.symm (e (g⁻¹ (e.symm y)))) ↔
    r (g⁻¹ (e.symm x)) (g⁻¹ (e.symm y))
  rw [e.symm_apply_apply,e.symm_apply_apply]

variable [Fintype X] [Fintype T]
open Cut

def renameSpace : H K (⊥ : Setoid X) ⊤ ≃ₗ[K] H K (⊥ : Setoid T) ⊤ :=
  Send.pass K (rename e).toOrderEmbedding (rename e).map_bot (rename e).map_top
    (fun y _ _ => (rename e).surjective y)

theorem renamed (g : Perm X) (z : H K (⊥ : Setoid X) ⊤) :
    Send.byIso K (translate (e.permCongrHom g)) (translate (e.permCongrHom g)).map_bot
        (translate (e.permCongrHom g)).map_top (renameSpace K e z) =
      renameSpace K e (Send.byIso K (translate g) (translate g).map_bot
        (translate g).map_top z) :=
  Send.diagram (rename e).toOrderEmbedding (rename e).map_bot (rename e).map_top
    (fun y _ _ => (rename e).surjective y)
    (rename e).toOrderEmbedding (rename e).map_bot (rename e).map_top
    (fun y _ _ => (rename e).surjective y)
    (translate g) (translate g).map_bot (translate g).map_top
    (translate (e.permCongrHom g)) (translate (e.permCongrHom g)).map_bot
    (translate (e.permCongrHom g)).map_top (intertwine_rename e g) z

end Flags.Partition.Normal

end LieVertices

end
end CommutingLifts
