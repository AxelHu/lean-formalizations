module
public import CommutingLifts.LieVerticesLieSource

/-!
# Measuring a corner by the number of primitive orthogonal factors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual

namespace Marks

section
variable {A B : Type} [Ring A] [Ring B] {e : A} {n : ℕ}

/-- No vector-space structure on a Brauer isomorphism is needed. -/
def Size (e : A) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Nonempty (Decomposition e ι) ∧ Fintype.card ι = n

theorem Size.map (h : Size e n) (f : A ≃+* B) : Size (f e) n := by
  obtain ⟨ι,fi,⟨d⟩,rfl⟩ := h
  exact ⟨ι,fi,⟨d.map f⟩,rfl⟩

theorem Size.total {ι : Type} [Fintype ι] (x : ι → A) (a : ι → ℕ)
    (s : ∀ i, Size (x i) (a i)) (orth : ∀ i j, i ≠ j → x i * x j = 0) :
    (∑ i, x i = 1) → Size (1 : A) (∑ i, a i) := by
  intro hs
  choose κ f h hk using s
  let t := Decomposition.flatten x (fun i => Classical.choice (h i)) orth
    hs
  refine ⟨Σ i, κ i,inferInstance,⟨t⟩,?_⟩
  rw [Fintype.card_sigma]
  exact sum_congr rfl (fun i _ => hk i)

theorem Size.corner (h : Size (1 : A) n)
    (f : A →+ B) (hf : ∀ x y, f (x*y) = f x * f y) (hi : Function.Injective f)
    (onto : ∀ y : B, Inside (f 1) y → ∃ x, f x = y) : Size (f 1) n := by
  obtain ⟨ι,fi,⟨d⟩,rfl⟩ := h
  have prim (i : ι) : Primitive (f (d.p i)) := by
    refine ⟨fun h0 => (d.prim i).nonzero (hi (h0.trans (map_zero f).symm)),?_,?_⟩
    · exact (hf _ _).symm.trans (congrArg f (d.prim i).idem.eq)
    · intro y hy hey hn
      have hsub : Inside (f 1) (f (d.p i)) :=
        ⟨by rw [← hf,one_mul],by rw [← hf,mul_one]⟩
      obtain ⟨z,rfl⟩ := onto y (hsub.restrict hy)
      apply congrArg f
      apply (d.prim i).minimal
      · exact ⟨hi ((hf _ _).trans hy.1),hi ((hf _ _).trans hy.2)⟩
      · exact hi ((hf _ _).trans hey.eq)
      · exact fun h0 => hn ((congrArg f h0).trans (map_zero f))
  exact ⟨ι,fi,⟨{
    p := fun i => f (d.p i)
    prim := prim
    orthogonal := fun i j h => by rw [← hf,d.orthogonal i j h,map_zero]
    total := by rw [← map_sum,d.total] }⟩,rfl⟩

end

variable {Y K : Type} [Field K] [AddCommGroup Y] [Module K Y]

theorem matrix [FiniteDimensional K Y] : Size (1 : End K Y) (finrank K Y) := by
  obtain ⟨ι,fi,⟨d⟩⟩ := Actual.decompose (show IsIdempotentElem (1 : End K Y) from one_mul _)
  exact ⟨ι,fi,⟨d⟩,(matrix_count d).symm⟩

theorem Size.dimension {n : ℕ} (h : Size (1 : End K Y) n) : finrank K Y = n := by
  obtain ⟨ι,fi,⟨d⟩,rfl⟩ := h
  exact matrix_count d

end Marks

end LieVertices

end
end CommutingLifts
