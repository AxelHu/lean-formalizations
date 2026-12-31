module

public import CommutingLifts.LieVerticesYoungLetters

/-!
# The compression map retracts the derived alphabet
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical TensorProduct

variable {A K : Type} [CommRing K] {x : A}

def actLetter (K : Type) [CommRing K] (x a : A) : Module.End K (W K (Rest x)) :=
  if h : a = x then raiseIndex else LinearMap.mulLeft K (X K ((⟨a,h⟩,0) : Rest x))

/-- Let the pivot act by the shift derivation, all other letters by multiplication. -/
def compress (x : A) : W K A →ₗ[K] W K (Rest x) :=
  (LinearMap.applyₗ 1).comp (insertLetters (actLetter K x)).toLinearMap

theorem compress_one : compress x (1 : W K A) = 1 := by
  change insertLetters (K := K) (actLetter K x) 1 1 = 1
  rw [map_one (insertLetters (K := K) (actLetter K x))]
  rfl

theorem compress_cons (a : A) (u : W K A) :
    compress x (X K a * u) = actLetter K x a (compress x u) := by
  change insertLetters (K := K) (actLetter K x) (X K a * u) 1 = _
  rw [map_mul,insert_X]
  rfl

theorem compress_pivot (u : W K A) :
    compress x (X K x * u) = raiseIndex (compress x u) := by
  rw [compress_cons,actLetter,dite_eq_left rfl]

theorem compress_other {a : A} (ha : a ≠ x) (u : W K A) :
    compress x (X K a * u) = X K ((⟨a,ha⟩,0) : Rest x) * compress x u := by
  rw [compress_cons,actLetter,dite_eq_right ha,LinearMap.mulLeft_apply]

theorem compress_ad (b : Rest x) (u : W K A) :
    compress x (expand x (X K b) * u) = X K b * compress x u := by
  obtain ⟨a,i⟩ := b
  induction i generalizing u with
  | zero =>
    rw [expand_X,adWord]
    exact compress_other a.property _
  | succ i ih =>
    change compress x (expand x (X K (up (a,i))) * u) = _
    rw [expand_up,bracket,sub_mul,map_sub,mul_assoc,mul_assoc,compress_pivot,ih,ih,
      compress_pivot,raise_cons,add_sub_cancel_right]
    rfl

theorem compress_mul (v : W K (Rest x)) (u : W K A) :
    compress x (expand x v * u) = v * compress x u := by
  induction v using on_cons with
  | one => rw [map_one,one_mul,one_mul]
  | cons a v ih => rw [map_mul (expand x),mul_assoc,compress_ad,ih,mul_assoc]
  | add _ _ ha hb => rw [map_add,add_mul,map_add,ha,hb,add_mul]
  | smul _ _ ha => rw [map_smul,Algebra.smul_mul_assoc,map_smul,ha,Algebra.smul_mul_assoc]

theorem compress_expand (v : W K (Rest x)) : compress x (expand x v) = v := by
  simpa only [compress_one,mul_one] using compress_mul v 1

theorem expand_injective : Function.Injective (expand (K := K) x) :=
  Function.LeftInverse.injective compress_expand

theorem prim_of_expand {v : W K (Rest x)} (h : expand x v ∈ primitives K A) :
    v ∈ primitives K (Rest x) :=
  prim_reflect (expand x) expand_prim_X (compress x) compress_expand h

end
end CommutingLifts.LieVertices.Young
