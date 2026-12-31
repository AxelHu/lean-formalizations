module

public import CommutingLifts.LieVerticesHigherProjection

/-!
# Separate the distinguished complement before taking cohomology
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

def stack (R : Type) [CommRing R] {I J A : Type} [AddCommGroup A] [Module R A] :
    ((J → A) × (I → J → A)) ≃ₗ[R] (J → Copies I A) where
  toFun x j i := i.elim (x.1 j) (fun t => x.2 t j)
  invFun y := (fun j => y j none,fun i j => y j (some i))
  left_inv _ := rfl
  right_inv x := by funext j i; cases i <;> rfl
  map_add' _ _ := by funext j i; cases i <;> rfl
  map_smul' _ _ := by funext j i; cases i <;> rfl

theorem copy_step (i : Option I) :
    Equivariant (copies ρ I) ρ (LinearMap.proj i) := fun _ _ => rfl

variable (C : Model R G) (I : Type)

abbrev Block (n : ℕ) (A : Type) := Row C n A × (I → Row C n A)

def blockD (n : ℕ) : Block C I n A →ₗ[R] Block C I (n+1) A :=
  (C.d ρ n).prodMap (post (C.d ρ n))

theorem stack_d (n : ℕ) (x : Block C I n A) :
    C.d (copies ρ I) n (stack R x) = stack R (blockD ρ C I n x) := by
  funext j i
  have h := C.natural _ _ _ (copy_step ρ i) n (stack R x)
  exact (congrFun h j).symm.trans (by cases i <;> rfl)

theorem stack_kernel (n : ℕ) (x : Block C I n A) :
    C.d (copies ρ I) n (stack R x) = 0 ↔ blockD ρ C I n x = 0 := by
  rw [stack_d]
  exact ⟨fun h => (stack R).injective (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩

omit [CommGroup B] in
theorem stack_total [Fintype I] [Fintype B] (n : ℕ) (x : Block C I n A) :
    post (aug R I B A) (post (constants R I B A) (stack R x)) =
      (Fintype.card B : R) • (x.1 + ∑ i, x.2 i) := by
  funext j
  rw [post_apply,post_apply,aug_constants,Pi.smul_apply,Pi.add_apply,Finset.sum_apply]
  rfl

end Line

end
end CommutingLifts.LieVertices.Higher
