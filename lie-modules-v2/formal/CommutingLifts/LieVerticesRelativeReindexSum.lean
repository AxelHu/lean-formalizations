module
public import CommutingLifts.LieVerticesRelativeRecursion

/-!
# Changing coordinates in a sum of parallel augmentation maps
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

namespace Coordinates

variable {R I J A B X : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup X] [Module R X]

def reindex (e : I ≃ J) (l : A ≃ₗ[R] B) : (J → A) ≃ₗ[R] (I → B) :=
  (LinearEquiv.funCongrLeft R A e).trans (LinearEquiv.piCongrRight fun _ => l)

theorem at_index (e : I ≃ J) (l : A ≃ₗ[R] B) (g : J → A) (i : I) :
    reindex e l g i = l (g (e i)) := rfl

def total (R I A : Type) [CommRing R] [AddCommGroup A] [Module R A] [Fintype I] :
    (I → A) →ₗ[R] A where
  toFun g := ∑ i, g i
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum]

variable [Fintype I] [Fintype J]

theorem total_change (e : I ≃ J) (l : A ≃ₗ[R] B) (g : J → A) :
    total R I B (reindex e l g) = l (total R J A g) := by
  change ∑ i, l (g (e i)) = l (∑ j, g j)
  rw [← map_sum,Equiv.sum_comp]

theorem total_surjective (e : I ≃ J) (l : A ≃ₗ[R] B)
    (h : Function.Surjective (total R J A)) : Function.Surjective (total R I B) := by
  intro a
  obtain ⟨b,rfl⟩ := l.surjective a
  obtain ⟨g,rfl⟩ := h b
  exact ⟨_,total_change e l g⟩

theorem total_exact (e : I ≃ J) (l : A ≃ₗ[R] B) {i : X →ₗ[R] (J → A)}
    (h : Function.Exact i (total R J A)) :
    Function.Exact ((reindex e l).toLinearMap.comp i) (total R I B) := by
  intro y
  obtain ⟨g,rfl⟩ := (reindex e l).surjective y
  rw [total_change,map_eq_zero_iff _ l.injective,h]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,(reindex e l).injective hx⟩

end Coordinates

end
end CommutingLifts.LieVertices.Relative
