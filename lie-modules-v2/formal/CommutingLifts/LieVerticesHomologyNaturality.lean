module
public import CommutingLifts.LieVerticesHomologyTransport

/-!
# Naturality squares for relabelling actions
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

variable {T U : Type} [Fintype T] [Fintype U] {a : Matrix T T K} {b : Matrix U U K}

theorem square (p : X ≃ T) (q : Y ≃ U) (t : T ≃ U)
    (hp : ∀ i j, a (p i) (p j) = d i j) (hq : ∀ i j, b (q i) (q j) = e i j)
    (ht : ∀ i j, b (t i) (t j) = a i j)
    (h : ∀ i, q (s i) = t (p i)) (v : Homology (lin d)) :
    hom q hq (hom s hs v) = hom t ht (hom p hp v) := by
  obtain ⟨x,rfl⟩ := (boundaries _).mkQ_surjective v
  simp only [onClass]
  refine congrArg _ (Subtype.ext ?_)
  change forward K q (forward K s x.val) = forward K t (forward K p x.val)
  funext j
  obtain ⟨i,rfl⟩ := q.surjective j
  obtain ⟨k,rfl⟩ := s.surjective i
  rw [at_image,at_image,h,at_image,at_image]

theorem identity (r : X ≃ X) (hr : ∀ i j, d (r i) (r j) = d i j)
    (h : ∀ i, r i = i) (v : Homology (lin d)) : hom r hr v = v := by
  obtain ⟨x,rfl⟩ := (boundaries _).mkQ_surjective v
  exact transport _ _ x x (fun i => congrArg x.val (h i))

variable [DecidableEq X] {G : Type} [Group G]
    (σ : G →* Equiv.Perm X) (hσ : ∀ g i j, d (σ g i) (σ g j) = d i j)

theorem rho_eq (sq : d*d = 0) (g : G) (v : Homology (lin d)) :
    rho σ hσ sq g v = hom (σ g) (hσ g) v := by
  obtain ⟨x,rfl⟩ := (boundaries _).mkQ_surjective v
  let m := cyclePerm (σ g) (hσ g)
  refine (read_mk sq (LinearEquiv.refl K _) m x).trans ?_
  symm
  refine transport _ _ x ⟨_,preserves m x⟩ ?_
  intro i
  change ∑ j, perm K (σ g) (σ g i) j * x.val j = x.val i
  simp [perm,ite_mul]

end Move

end LieVertices

end
end CommutingLifts
