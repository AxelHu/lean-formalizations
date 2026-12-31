module

public import CommutingLifts.LieVerticesHigherStack

/-!
# Constant inflation on the entire family is a quasi-isomorphism
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B I A : Type} [CommRing R] [Group G] [CommGroup B] [AddCommGroup A] [Module R A]

namespace Line

variable (χ : Option I → G →* B) (ρ : Rep R G A)

open Tensor

variable [Fintype B] [Fintype I] (C : Model R G) (s : B) (hs : Generates s)

def simultaneous (n : ℕ) : Block C I (n+1) A →ₗ[R] Tot C (n+1) (Families I B A) :=
  (inflate C (fixedCopies χ ρ s hs) n).comp (stack R).toLinearMap

omit [Fintype I] in
theorem same_map (n : ℕ) (x : Block C I (n+1) A) :
    simultaneous χ ρ C s hs n x = head (post (constants R I B A) (stack R x)) := rfl

omit [Fintype I] in
theorem simultaneous_d (n : ℕ) (x : Block C I (n+1) A) :
    diff C (cyclic (middle χ ρ) s) (n+1) false (simultaneous χ ρ C s hs n x) =
      simultaneous χ ρ C s hs (n+1) (blockD ρ C I (n+1) x) := by
  change diff C (cyclic (middle χ ρ) s) (n+1) false (inflate C (fixedCopies χ ρ s hs) n (stack R x)) =
    inflate C (fixedCopies χ ρ s hs) (n+1) (stack R (blockD ρ C I (n+1) x))
  rw [inflate_d,stack_d]

omit [Fintype I] in
theorem simultaneous_onto (n : ℕ) (x : Tot C (n+1) (Families I B A))
    (hx : diff C (cyclic (middle χ ρ) s) (n+1) false x = 0) :
    ∃ y t, blockD ρ C I (n+1) y = 0 ∧
      simultaneous χ ρ C s hs n y + diff C (cyclic (middle χ ρ) s) n false t = x := by
  obtain ⟨u,t,hu,ht⟩ := inflate_onto C (fixedCopies χ ρ s hs) (middle_columns χ ρ s hs) n hx
  obtain ⟨y,rfl⟩ := (stack R).surjective u
  exact ⟨y,t,(stack_kernel ρ C I _ _).mp hu,ht⟩

omit [Fintype I] in
theorem simultaneous_reflect (n : ℕ) (x : Block C I (n+2) A)
    (t : Tot C (n+1) (Families I B A))
    (ht : diff C (cyclic (middle χ ρ) s) (n+1) false t = simultaneous χ ρ C s hs (n+1) x) :
    ∃ y, blockD ρ C I (n+1) y = x := by
  obtain ⟨u,hu⟩ := inflate_reflect C (fixedCopies χ ρ s hs) (middle_columns χ ρ s hs)
    n (x := stack R x) (y := t) ht
  obtain ⟨y,rfl⟩ := (stack R).surjective u
  exact ⟨y,(stack R).injective ((stack_d ρ C I _ _).symm.trans hu)⟩

end Line

end
end CommutingLifts.LieVertices.Higher
