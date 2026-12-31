module

public import CommutingLifts.LieVerticesHigherComplements

/-!
# The vertical columns of the complement families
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

def constants (R I B A : Type) [CommRing R] [AddCommGroup A] [Module R A] :
    Copies I A →ₗ[R] Families I B A where
  toFun u i _ := u i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem constants_inj : Function.Injective (constants R I B A) :=
  fun _ _ h => funext fun i => congrFun (congrFun h i) 1

variable [Fintype B] (s : B) (hs : Generates s)

def fixedCopies (s : B) (hs : Generates s) :
    Constants (cyclic (middle χ ρ) s) (copies ρ I) where
  f := constants R I B A
  inj := constants_inj
  move _ _ := rfl
  closed x := by
    change vertical (middle χ ρ) s (constants R I B A x) - constants R I B A x = 0
    apply sub_eq_zero.mpr
    funext i b
    rw [middle_translate]
    rfl
  lift x hx := by
    have hf := generator_fixed (middle χ ρ) hs (x := x) (sub_eq_zero.mp hx)
    refine ⟨fun i => x i 1,?_⟩
    funext i b
    have he := congrFun (congrFun (hf b) i) 1
    rw [middle_translate,one_mul] at he
    exact he.symm

theorem middle_trace : TraceOne (middle χ ρ) := by
  let e : End R (Families I B A) :=
    { toFun := fun x i b => if b = 1 then x i b else 0
      map_add' := by intro u v; funext i b; by_cases h : b = 1 <;> simp [h]
      map_smul' := by intro r v; funext i b; by_cases h : b = 1 <;> simp [h] }
  refine ⟨e,fun x => ?_⟩
  funext i b
  rw [Finset.sum_apply,Finset.sum_apply,sum_eq_single b⁻¹]
  · rw [middle_translate]
    change (if b * b⁻¹ = 1 then vertical (middle χ ρ) (b⁻¹)⁻¹ x i (b*b⁻¹) else 0) = x i b
    simp [middle_translate]
  · intro g _ hg
    rw [middle_translate]
    exact ite_eq_right fun h => hg (inv_eq_of_mul_eq_one_right h).symm
  simp

include hs in
theorem middle_columns : ExactColumns (cyclic (middle χ ρ) s) :=
  trace_exact _ s hs (middle_trace χ ρ)

end Line

end
end CommutingLifts.LieVertices.Higher
