module

public import CommutingLifts.LieVerticesYoungCoproduct

/-!
# Lazard elimination and the derived letters
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical TensorProduct

variable {A K : Type} [CommRing K] {x : A}

/-- Replace each letter different from the pivot by all its iterated adjoints. -/
abbrev Rest (x : A) := {a : A // a ≠ x} × ℕ

def up (b : Rest x) : Rest x := (b.1,b.2+1)

def adWord (K : Type) [CommRing K] (x a : A) : ℕ → W K A
  | 0 => X K a
  | i+1 => bracket (X K x) (adWord K x a i)

def expand (x : A) : W K (Rest x) →ₐ[K] W K A :=
  insertLetters (fun b => adWord K x b.1.val b.2)

theorem expand_X (b : Rest x) : expand x (X K b) = adWord K x b.1.val b.2 :=
  insert_X _ b

theorem expand_up (b : Rest x) :
    expand x (X K (up b)) = bracket (X K x) (expand x (X K b)) := by
  rw [expand_X, expand_X, up, adWord]

theorem expand_prim_X (b : Rest x) : expand x (X K b) ∈ primitives K A := by
  rw [expand_X]
  induction b.2 with
  | zero => exact prim_X _
  | succ i ih => exact prim_bracket (prim_X x) ih

theorem expand_prim {v : W K (Rest x)} (h : v ∈ primitives K (Rest x)) :
    expand x v ∈ primitives K A := prim_map _ expand_prim_X h

def raiseWord (K : Type) [CommRing K] : List (Rest x) → W K (Rest x)
  | [] => 0
  | b :: u => X K (up b) * letterWord K u + X K b * raiseWord K u

/-- The derivation determined by raising the adjoint indices. -/
def raiseIndex : W K (Rest x) →ₗ[K] W K (Rest x) := extend (raiseWord K)

theorem raise_one : raiseIndex (1 : W K (Rest x)) = 0 := by
  rw [← nil_eq_one,raiseIndex,extend_word,raiseWord]

theorem raise_cons (b : Rest x) (u : W K (Rest x)) :
    raiseIndex (X K b * u) = X K (up b) * u + X K b * raiseIndex u := by
  induction u using on_words with
  | word v => rw [← cons_eq_mul,raiseIndex,extend_word,raiseWord,extend_word]
  | add a b ha hb => rw [mul_add,map_add,ha,hb,mul_add,map_add,mul_add]; abel
  | smul r a ha =>
    rw [Algebra.mul_smul_comm,map_smul,ha,smul_add,Algebra.mul_smul_comm,map_smul,
      Algebra.mul_smul_comm]

theorem expand_raise (u : W K (Rest x)) :
    expand x (raiseIndex u) = bracket (X K x) (expand x u) := by
  induction u using on_cons with
  | one => rw [raise_one,map_zero,map_one,bracket,mul_one,one_mul,sub_self]
  | cons b u ih =>
    rw [raise_cons,map_add,map_mul,map_mul,map_mul,expand_up,ih]
    simp only [bracket,sub_mul,mul_sub,mul_assoc]
    abel
  | add _ _ ha hb =>
    rw [map_add,map_add,map_add,ha,hb]
    simp only [bracket,mul_add,add_mul]
    abel
  | smul _ _ ha =>
    rw [map_smul,map_smul,map_smul,ha,bracket,bracket,Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc,smul_sub]

end
end CommutingLifts.LieVertices.Young
