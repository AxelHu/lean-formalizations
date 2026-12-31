module
public import CommutingLifts.LieVerticesBoxKernels

/-!
# Künneth isomorphism for finite based complexes, with its value on cycles
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction Matrix
open scoped TensorProduct Kronecker

namespace Box

variable {X Y K : Type} [Field K] [Fintype X] [Fintype Y]

open Cancellation
variable [DecidableEq X] [DecidableEq Y] {d : Matrix X X K} {e : Matrix Y Y K}
    {w : X → ℤ} {u : Y → ℤ} {n m : ℤ}

variable (a : Retraction (lin d)) (b : Retraction (lin e))
    (c : Retraction (lin (total w d e)))

theorem project {Z : Type} [Fintype Z] [DecidableEq Z] {D : Matrix Z Z K}
    (r : Retraction (lin D)) {F H : Matrix Z Z K} (he : F + (D*H + H*D) = 1)
    (y : Homology (lin D)) : r.π (F *ᵥ r.ι y) = y := by
  have h := congrArg (fun t => t *ᵥ r.ι y) he
  rw [add_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      show D *ᵥ r.ι y = 0 from r.closed y,mulVec_zero,add_zero,one_mulVec] at h
  have eq := congrArg r.π h
  rw [map_add,show r.π (D *ᵥ (H *ᵥ r.ι y)) = 0 from r.kills _,add_zero,r.retract] at eq
  exact eq

variable (hd : Step w d) (cd : Concentrated w d n)
    (he : Step u e) (ce : Concentrated u e m)

theorem sq_of {X : Type} [Fintype X] [DecidableEq X] {d : Matrix X X K}
    (s : Retraction (lin d)) : d*d = 0 :=
  Matrix.toLinAlgEquiv'.injective ((map_mul _ _ _).trans (s.sq.trans (map_zero _).symm))

include hd cd he ce in
theorem onto : Function.Surjective (combine a b c) := by
  obtain ⟨f,h,x,hh,eh⟩ := normalized hd (sq_of a) cd
  obtain ⟨g,k,z,hk,_⟩ := normalized he (sq_of b) ce
  intro y
  refine ⟨separate a b ((f ⊗ₖ g) *ᵥ c.ι y),?_⟩
  rw [restored a b c f g x.closed z.closed hd]
  refine project c (H := (sign w K*f) ⊗ₖ k + h ⊗ₖ (1 : Matrix Y Y K)) ?_ y
  rw [mul_add,add_mul,add_add_add_comm,← add_assoc,second x k hk,first h eh hh]

include hd cd he ce in
theorem kunneth : ∃ t : Homology (lin d) ⊗[K] Homology (lin e) ≃ₗ[K]
      Homology (lin (total w d e)),
    ∀ v y, lin d v = 0 → lin e y = 0 → t (a.π v ⊗ₜ[K] b.π y) = c.π (pure v y) := by
  exact ⟨LinearEquiv.ofBijective (combine a b c)
    ⟨injective a b c,onto a b c hd cd he ce⟩,fun _ _ hv ht => pure_class a b c hd hv ht⟩

end Box

end LieVertices

end
end CommutingLifts
