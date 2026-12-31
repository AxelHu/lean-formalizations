module

public import CommutingLifts.LieVerticesHigherTrace

/-!
# The tensor model computes group cohomology
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B A M : Type} [CommRing R] [Group G] [Group B] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

open Tensor

variable [Fintype B]

def constantCoind (R G B A : Type) [CommRing R] [Group G] [Group B]
    [AddCommGroup A] [Module R A] : (G → A) →ₗ[R] (G × B → A) where
  toFun x t := x t.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coindConstants (R G A : Type) [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    (s : B) (hs : Generates s) :
    Constants (cyclic (coind R (G × B) A) s) (coind R G A) where
  f := constantCoind R G B A
  inj _ _ h := funext fun g => congrFun h (g,1)
  move _ _ := rfl
  closed x := sub_eq_zero.mpr (show vertical (coind R (G × B) A) s (constantCoind R G B A x) =
      constantCoind R G B A x from funext fun t => congrArg x (mul_one t.1))
  lift y hy := by
    have hf := generator_fixed (coind R (G × B) A) hs (x := y) (sub_eq_zero.mp hy)
    refine ⟨fun g => y (g,1),?_⟩
    funext t
    have ht : y ((t.1,1) * (1,t.2)) = y (t.1,1) := congrFun (hf t.2) (t.1,1)
    change y (t.1,1) = y t
    simpa using ht.symm

theorem tensor_resolves (C : Model R G) (hc : C.Resolves) (s : B) (hs : Generates s) :
    (tensorModel C s hs).Resolves :=
  fun A _ _ => inflate_acyclic C (coindConstants R G A s hs)
    (trace_exact _ s hs (trace_coind R G B A)) (hc A)

def tensorIso (C : Model R G) (hc : C.Resolves) (s : B) (hs : Generates s)
    (ρ : Rep R (G × B) A) (n : ℕ) :
    (tensorModel C s hs).H ρ n ≃ₗ[R] GroupH ρ n :=
  (tensorModel C s hs).comparison (tensor_resolves C hc s hs) n ρ

end
end CommutingLifts.LieVertices.Higher
