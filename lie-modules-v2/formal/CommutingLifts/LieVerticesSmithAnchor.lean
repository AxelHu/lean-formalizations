module

public import CommutingLifts.LieVerticesSmithApplications

/-!
# Rebracketing with a chosen first letter

Keep only monomials starting with the chosen letter. Rebracketing
then gives the identity on multilinear Lie elements. This will
give a splitting on every subgroup fixing a letter.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Word CommutingLifts.LieVertices.Small Dynkin Submodule

def keep {K T : Type} [CommRing K] [Monoid T] (P : T → Prop) :
    End K (MonoidAlgebra K T) :=
  (MonoidAlgebra.basis T K).constr K (fun t => if P t then of K T t else 0)

theorem keep_of {K T : Type} [CommRing K] [Monoid T] (P : T → Prop) (t : T) :
    keep P (of K T t) = if P t then of K T t else 0 := by
  unfold keep
  rw [of_apply,← basis_apply,Basis.constr_basis,basis_apply,of_apply]

variable {K B : Type} [CommRing K]

def firstPart (a : B) : End K (W K B) :=
  keep (fun w : FreeMonoid B => w.toList.head? = some a)

theorem firstPart_word (a : B) (v : List B) :
    firstPart a (letterWord K v) = if v.head? = some a then letterWord K v else 0 := by
  unfold firstPart letterWord
  rw [keep_of]
  congr 1

theorem firstPart_at (a : B) (x : W K B) (v : List B) :
    atWord v (firstPart a x) = if v.head? = some a then atWord v x else 0 := by
  induction x using MonoidAlgebra.induction_on with
  | of t =>
    change atWord v (firstPart a (letterWord K t.toList)) =
      if v.head? = some a then atWord v (letterWord K t.toList) else 0
    by_cases h : t.toList = v
    · subst v
      by_cases e : t.toList.head? = some a <;> simp [firstPart_word,e]
    by_cases e : t.toList.head? = some a <;> simp [firstPart_word,e,h]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]; split <;> simp
  | smul r x hx => rw [map_smul,map_smul,map_smul,hx]; split <;> simp

theorem firstPart_comb (a : B) (x : List B) (hx : a ∉ x) :
    firstPart a (comb K (a :: x)) = letterWord K (a :: x) := by
  apply MonoidAlgebra.ext
  ext t
  change atWord t.toList (firstPart a (comb K (a :: x))) =
    atWord t.toList (letterWord K (a :: x))
  rw [firstPart_at,at_word]
  cases t.toList with
  | nil => simp
  | cons b v =>
    by_cases h : b = a
    · subst b
      simp [comb_first a x v hx]
    simp [h,Ne.symm h]

theorem bracket_firstPart {a : B} {s : List B} (hd : s.Nodup)
    {x : W K B} (hx : x ∈ anchor K a s) :
    bracketWords (firstPart a x) = x := by
  induction hx using span_induction with
  | mem y hy =>
    obtain ⟨v,hv,rfl⟩ := hy
    rw [firstPart_comb _ _ (hv.symm.nodup hd).notMem,bracket_word]
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul r x _ hx => rw [map_smul,map_smul,hx]

end
end CommutingLifts.LieVertices.Smith
