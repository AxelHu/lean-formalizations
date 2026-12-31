module

public import CommutingLifts.LieVerticesWordBrackets

/-!
# Linear extension and substitution in the associative word algebra
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical

variable {A B K S : Type} [CommRing K] [Ring S] [Algebra K S]

abbrev X (K : Type) [CommRing K] (a : A) := letterWord K [a]

theorem nil_eq_one : letterWord K ([] : List A) = 1 :=
  map_one (MonoidAlgebra.of K (FreeMonoid A))

theorem cons_eq_mul (a : A) (v : List A) :
    letterWord K (a :: v) = X K a * letterWord K v := (concat [a] v).symm

theorem on_words {motive : W K A → Prop} (z : W K A)
    (word : ∀ u, motive (letterWord K u))
    (add : ∀ u v, motive u → motive v → motive (u+v))
    (smul : ∀ (r : K) u, motive u → motive (r • u)) : motive z :=
  MonoidAlgebra.induction_on z (fun m => word m.toList) add smul

theorem on_cons {motive : W K A → Prop} (z : W K A)
    (one : motive 1) (cons : ∀ a u, motive u → motive (X K a * u))
    (add : ∀ u v, motive u → motive v → motive (u+v))
    (smul : ∀ (r : K) u, motive u → motive (r • u)) : motive z := by
  refine on_words z (fun w => ?_) add smul
  induction w with
  | nil => rwa [nil_eq_one]
  | cons a w ih => rw [cons_eq_mul]; exact cons _ _ ih

def extend {U : Type} [AddCommGroup U] [Module K U] (f : List A → U) :
    W K A →ₗ[K] U :=
  (MonoidAlgebra.basis (FreeMonoid A) K).constr K (fun w => f w.toList)

theorem extend_word {U : Type} [AddCommGroup U] [Module K U] (f : List A → U)
    (w : List A) : extend (K := K) f (letterWord K w) = f w := by
  let b := MonoidAlgebra.basis (FreeMonoid A) K
  change b.constr K _ (b (FreeMonoid.ofList w)) = _
  rw [Basis.constr_basis]

def insertLetters (f : A → S) : W K A →ₐ[K] S :=
  MonoidAlgebra.lift K _ _ (FreeMonoid.lift f)

@[simp] theorem insert_X (f : A → S) (a : A) :
    insertLetters (K := K) f (X K a) = f a := by
  rw [insertLetters,X,letterWord,MonoidAlgebra.lift_of]
  exact FreeMonoid.lift_eval_of f a

theorem ext_words (u v : W K A) (h : ∀ w, atWord w u = atWord w v) : u = v := by
  ext w
  exact h w.toList

theorem coeff_one (u : List A) :
    atWord (K := K) u 1 = if [] = u then 1 else 0 := by
  rw [← nil_eq_one,at_word]

end
end CommutingLifts.LieVertices.Young
