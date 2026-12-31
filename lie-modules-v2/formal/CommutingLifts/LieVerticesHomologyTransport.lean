module
public import CommutingLifts.LieVerticesRelabel

/-!
# Cohomology equivalences induced by changes of labels
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction

namespace Move

variable {K X Y : Type} [Field K] [Fintype X] [Fintype Y]
    {d : Matrix X X K} {e : Matrix Y Y K} (s : X ≃ Y)
    (hs : ∀ i j, e (s i) (s j) = d i j)

def forward (K : Type) [Field K] (s : X ≃ Y) : (X → K) ≃ₗ[K] (Y → K) :=
  LinearEquiv.funCongrLeft K K s.symm

omit [Fintype X] [Fintype Y] in
@[simp] theorem at_image (v : X → K) (i : X) :
    forward K s v (s i) = v i := by
  change v (s.symm (s i)) = v i
  rw [s.symm_apply_apply]

include hs
theorem intertwine (v : X → K) :
    lin e (forward K s v) = forward K s (lin d v) := by
  funext j
  obtain ⟨i,rfl⟩ := s.surjective j
  rw [at_image]
  change ∑ a, e (s i) a * forward K s v a = ∑ a, d i a * v a
  rw [← s.sum_comp (fun a => e (s i) a * forward K s v a)]
  simp only [hs,at_image]

theorem onKer :
    (LinearMap.ker (lin d)).map (forward K s).toLinearMap = LinearMap.ker (lin e) := by
  ext v
  obtain ⟨u,rfl⟩ := (forward K s).surjective v
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
    LinearMap.mem_ker,intertwine s hs,map_eq_zero_iff _ (LinearEquiv.injective _)]

def cyclesMap (hs : ∀ i j, e (s i) (s j) = d i j) :
    LinearMap.ker (lin d) ≃ₗ[K] LinearMap.ker (lin e) :=
  (forward K s).ofSubmodules _ _ (onKer s hs)

theorem onBoundary :
    (boundaries (lin d)).map (cyclesMap s hs).toLinearMap = boundaries (lin e) := by
  apply Submodule.ext
  intro v
  obtain ⟨u,rfl⟩ := (cyclesMap s hs).surjective v
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  change (∃ x, lin d x = u.val) ↔ ∃ y, lin e y = forward K s u.val
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(intertwine s hs x).trans (congrArg _ hx)⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := (forward K s).surjective y
    exact ⟨_,(forward K s).injective ((intertwine s hs x).symm.trans hy)⟩

def hom (hs : ∀ i j, e (s i) (s j) = d i j) :
    Homology (lin d) ≃ₗ[K] Homology (lin e) :=
  Submodule.Quotient.equiv _ _ (cyclesMap s hs) (onBoundary s hs)

theorem onClass (v : LinearMap.ker (lin d)) :
    hom s hs ((boundaries _).mkQ v) =
      (boundaries _).mkQ (cyclesMap s hs v) := rfl

theorem transport (v : LinearMap.ker (lin d)) (w : LinearMap.ker (lin e))
    (h : ∀ i, w.val (s i) = v.val i) :
    hom s hs ((boundaries _).mkQ v) = (boundaries _).mkQ w := by
  rw [onClass]
  refine congrArg _ (Subtype.ext ?_)
  change forward K s v.val = w.val
  funext j
  obtain ⟨i,rfl⟩ := s.surjective j
  rw [at_image,h]
end Move

end LieVertices

end
end CommutingLifts
