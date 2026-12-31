module

public import CommutingLifts.LieVerticesHigherZeroPair

/-!
# Indexing the surviving degrees in steps of one or two
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

/-- The degrees n-k, n-2k, ... which are still nonnegative. -/
abbrev Slot (k n : ℕ) := {d : ℕ // ∃ j : ℕ, d + k * j + k = n}

namespace Slot

variable {k n : ℕ}

theorem lt (h : 0 < k) (d : Slot k n) : d.val < n := by
  obtain ⟨j,hj⟩ := d.property
  omega

instance finite (k n : ℕ) : Finite (Slot k n) := by
  refine Finite.of_injective (fun d : Slot k n =>
    (⟨d.val,?_⟩ : Fin (n+1))) (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  obtain ⟨j,hj⟩ := d.property
  omega

theorem empty (h : n < k) : IsEmpty (Slot k n) := by
  constructor
  rintro ⟨_,j,hj⟩
  omega

def adjoin (k n : ℕ) : Option (Slot k n) → Slot k (n+k)
  | none => ⟨n,0,by simp⟩
  | some d => ⟨d.val,by
      obtain ⟨j,hj⟩ := d.property
      exact ⟨j+1,by rw [Nat.mul_succ]; omega⟩⟩

def step (n : ℕ) (h : 0 < k) : Option (Slot k n) ≃ Slot k (n+k) :=
  Equiv.ofBijective (adjoin k n) (by
    constructor
    · rintro (_|a) (_|b) he
      · rfl
      · exact ((lt h b).ne (congrArg (fun d : Slot k (n+k) => d.val) he).symm).elim
      · exact ((lt h a).ne (congrArg (fun d : Slot k (n+k) => d.val) he)).elim
      · exact congrArg some (Subtype.ext (congrArg (fun d : Slot k (n+k) => d.val) he))
    rintro ⟨d,j,hj⟩
    cases j with
    | zero =>
      rw [Nat.mul_zero] at hj
      exact ⟨none,Subtype.ext (show n = d by omega)⟩
    | succ j =>
      rw [Nat.mul_succ] at hj
      exact ⟨some ⟨d,j,by omega⟩,Subtype.ext rfl⟩)

variable {R : Type} [CommRing R] (D : ℕ → Space R)

abbrev Family (k n : ℕ) := (d : Slot k n) → (D d.val).carrier

def separate (n : ℕ) (h : 0 < k) :
    Family D k (n+k) ≃ₗ[R] (D n).carrier × Family D k n :=
  (LinearEquiv.piCongrLeft R (fun d : Slot k (n+k) => (D d.val).carrier)
    (step n h)).symm.trans (LinearEquiv.piOptionEquivProd R)

def low (h : n < k) : Family D k n ≃ₗ[R] (Empty → R) := by
  let := empty h
  exact LinearEquiv.ofSubsingleton _ _

end Slot

end
end CommutingLifts.LieVertices.Higher
