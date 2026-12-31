module
public import CommutingLifts.LieVerticesSlotMap

/-!
# One norm vector simultaneously detects the entire first factor
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Regular
open scoped TensorProduct
variable {G Z Y K I W : Type} [Group G] [Field K]
    [AddCommGroup Z] [Module K Z] [AddCommGroup Y] [Module K Y]
    [AddCommGroup W] [Module K W]
    (e : (I → Z ⊗[K] W) ≃ₗ[K] Y)

variable [Fintype G] [Finite I] (ρ : Representation K G Y)

theorem from_one_slot (i : I)
    (reach : ∀ j : I, ∃ g, ∀ w z, ρ g (pin e i w z) = pin e j w z)
    (active : ∃ y, (∑ g : G, ρ g y) ≠ 0) :
    ∃ w z, total ρ (pin e i w) z ≠ 0 := by
  by_contra! hz
  obtain ⟨y,hy⟩ := active
  apply hy
  refine pin_induction e (P := fun t => ∑ g : G, ρ g t = 0) ?_ ?_ ?_ y
  · simp
  · intro a b ha hb
    simp only [map_add,sum_add_distrib,ha,hb,zero_add]
  intro j w z
  obtain ⟨g,hg⟩ := reach j
  rw [← hg]
  have h := hz w z
  rw [total_apply,← Equiv.sum_comp (Equiv.mulRight g)
    (fun u => ρ u (pin e i w z))] at h
  exact Eq.trans (sum_congr rfl fun h' _ => by
    change _ = ρ (h'*g) (pin e i w z)
    rw [map_mul]
    rfl) h

theorem slot_norm (i : I)
    (move : ∀ g j w, ∃ k v, ∀ z, ρ g (pin e j w z) = pin e k v z)
    (reach : ∀ j : I, ∃ g, ∀ w z, ρ g (pin e i w z) = pin e j w z)
    (active : ∃ y, (∑ g : G, ρ g y) ≠ 0) :
    ∃ w, Function.Injective (total ρ (pin e i w)) := by
  obtain ⟨w,z,hz⟩ := from_one_slot e ρ i reach active
  refine ⟨w,injective_norm ?_ ⟨z,hz⟩⟩
  intro f
  refine ⟨operate e f,?_⟩
  intro x
  rw [total_apply,total_apply,map_sum]
  apply sum_congr rfl
  intro g _
  obtain ⟨k,v,hk⟩ := move g i w
  rw [hk,hk,operate_pin]

end Regular

end LieVertices

end
end CommutingLifts
