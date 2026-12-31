module

public import CommutingLifts.LieVerticesHigherSummand

/-!
# Two cyclic elementary factors and their finite products
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R M U V N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N]

open Powers

def HasFactors (p q : R) (A : Type) [AddCommGroup A] [Module R A] : Prop :=
  ∃ m n, Nonempty (A ≃ₗ[R] Blocks p q m n)

namespace HasFactors

variable {p q : R}

theorem empty [Subsingleton M] : HasFactors p q M :=
  ⟨0,0,⟨LinearEquiv.ofSubsingleton _ _⟩⟩

theorem first : HasFactors p q (Reduction p R) := ⟨1,0,⟨(oneFirst p q).symm⟩⟩

theorem second : HasFactors p q (Reduction q R) := ⟨0,1,⟨(oneSecond p q).symm⟩⟩

theorem ofEquiv (h : HasFactors p q M) (e : U ≃ₗ[R] M) : HasFactors p q U := by
  obtain ⟨m,n,⟨b⟩⟩ := h
  exact ⟨m,n,⟨e.trans b⟩⟩

theorem product (h : HasFactors p q U) (k : HasFactors p q V) :
    HasFactors p q (U × V) := by
  obtain ⟨a,b,⟨e⟩⟩ := h
  obtain ⟨c,d,⟨f⟩⟩ := k
  exact ⟨a+c,b+d,⟨(LinearEquiv.prodCongr e f).trans (combine _ _ _ _ _ _)⟩⟩

theorem family {I : Type} [Finite I] {A : I → Type} [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] (h : ∀ i, HasFactors p q (A i)) :
    HasFactors p q ((i : I) → A i) := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    have k := ih (A := fun i => A (e i)) (fun i => h (e i))
    exact k.ofEquiv (LinearEquiv.piCongrLeft R A e).symm
  | h_empty => exact empty
  | h_option ih =>
    have k := ih (A := fun i => A (some i)) (fun i => h (some i))
    exact ((h none).product k).ofEquiv (LinearEquiv.piOptionEquivProd R)

theorem killed (h : HasFactors p q M) (hd : q ∣ p) (x : M) : p • x = 0 := by
  obtain ⟨_,_,⟨e⟩⟩ := h
  apply e.injective
  rw [map_smul,killed_blocks hd,map_zero]

end HasFactors

end
end CommutingLifts.LieVertices.Higher
