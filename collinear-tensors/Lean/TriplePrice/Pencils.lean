module
public import TriplePrice.NormalizeFour
public import Mathlib.Algebra.CharP.Two

/-!
# A single middle contraction for both fourth-root tensors

Only one residue constraint is needed: r, r+1 and r²+r+1 must be nonzero.
The two pencils come from the actual integral slices by reduction.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Four

open Matrix
variable {A K : Type*} [CommRing A] [Field K]

def mix (t : A) (M : Idx → Mat A) : Mat A :=
  M 0 + t • M 1 + (1+t) • M 2 + M 3

theorem mix_apply (t : A) (M : Idx → Mat A) (j k : Idx) :
    mix t M j k = M 0 j k + t * M 1 j k + (1+t) * M 2 j k + M 3 j k := rfl

theorem mix_surround (t : A) (M N : Idx → Mat A) (d : Vec A)
    (h : ∀ y, M y = surround d (N y)) :
    mix t M = surround d (mix t N) := by
  ext j k
  simp only [mix_apply, h, surround, of_apply]
  ring

def P0 (r : K) : Mat K :=
  !![1,r+1,r,1; r+1,r+1,1,1; r,1,r,1; 1,1,1,1]

def P2 (r : K) : Mat K :=
  !![1,r+1,r+1,r+1; r+1,r,r+1,0; r+1,r+1,r+1,r+1; r+1,0,r+1,0]

theorem residual2_apply (i : A) (y j k : Idx) :
    residual2 i y j k =
      plain i y j * plain i y k - i * (extra i y j * extra i y k) := rfl

variable [CharP K 2]

theorem pencil_zero (f : A →+* K) (i t : A) (hi : f i = 1) :
    (mix t (residual0 i)).map f = P0 (f t) := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [mix_apply, residual0, vecMulVec_apply, low, tval, P0, hi,
      CharTwo.neg_eq, CharTwo.add_self_eq_zero] <;>
    ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 800000 in
theorem pencil_twist (f : A →+* K) (i t : A) (hi : f i = 1) :
    (mix t (residual2 i)).map f = P2 (f t) := by
  have h2 : f 2 = 0 := by rw [← one_add_one_eq_two, map_add, map_one, CharTwo.add_self_eq_zero]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [mix_apply, residual2_apply, plain, extra, root, tval, P2, hi,
      CharTwo.neg_eq, CharTwo.add_self_eq_zero, h2, sub_eq_add_neg]
  ring_nf
  simp [CharTwo.two_eq_zero]

end TriplePrice.Four
