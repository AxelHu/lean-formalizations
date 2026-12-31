module

public import CommutingLifts.LieVerticesHigherPeriod

/-!
# Tensor model over a product with a cyclic group
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B A M : Type} [CommRing R] [Group G] [Group B] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

open Tensor

variable [Fintype B] (C : Model R G) (s : B) (hs : Generates s)

theorem period_natural (ρ : Rep R (G × B) A) (σ : Rep R (G × B) M)
    (f : A →ₗ[R] M) (hf : Equivariant ρ σ f) (j : Bool) (x : A) :
    f ((cyclic ρ s).v j x) = (cyclic σ s).v j (f x) := by
  change f (period ρ s j x) = period σ s j (f x)
  cases j with
  | false => rw [difference,difference,map_sub]
             exact congrArg (· - f x) (hf (1,s) x)
  | true =>
    rw [norm,norm,map_sum]
    exact sum_congr rfl fun b _ => hf (1,b) x

def tensorModel (C : Model R G) (s : B) (hs : Generates s) : Model R (G × B) where
  idx := rows C
  empty := inferInstanceAs (IsEmpty Empty)
  pt := Sum.inl C.pt
  unique t := by
    cases t with
    | inl i => exact congrArg Sum.inl (C.unique i)
    | inr i => exact nomatch i
  d ρ n := diff C (cyclic ρ s) n false
  square ρ n := Tensor.square _ _ _ _
  natural ρ σ f hf n x :=
    Tensor.natural C _ _ f (fun g => hf (g,1)) (period_natural s ρ σ f hf) n false x
  start ρ x := (Tensor.start C (cyclic ρ s) false x).trans (cyclic_start ρ s hs _).symm

theorem finiteRows (hf : ∀ n, Finite (C.idx n)) (n : ℕ) : Finite (rows C n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ n ih =>
    let := hf (n+1)
    exact inferInstanceAs (Finite (C.idx (n+1) ⊕ rows C n))

end
end CommutingLifts.LieVertices.Higher
