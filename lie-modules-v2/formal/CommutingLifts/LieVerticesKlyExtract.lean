module

public import CommutingLifts.LieVerticesKlyLetter

/-!
# Pulling invariant pointwise factors out of the Dynkin product
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {K : Type} [Field K] {n j k : ℕ}


def encode (f : Sn n → K) : GroupRing K n :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)

theorem encode_apply (f : Sn n → K) (g : Sn n) : (encode f).coeff g = f g := by
  rw [encode,MonoidAlgebra.coeff_ofCoeff,Finsupp.equivFunOnFinite_symm_apply_apply]

theorem shift_coeff (f : GroupRing K n) (u g : Sn n) :
    (monomial K u * f).coeff g = f.coeff (u⁻¹*g) := by
  rw [monomial,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_single_mul_apply,one_mul]

theorem diff_coeff (f : GroupRing K n) (u g : Sn n) :
    ((1 - monomial K u) * f).coeff g = f.coeff g - f.coeff (u⁻¹*g) := by
  rw [sub_mul,one_mul,MonoidAlgebra.coeff_sub,sub_apply,shift_coeff]

/-- An invariant pointwise multiplier passes through all the initial factors,
without having to enumerate the signed terms of the group-algebra product. -/
theorem extract (m : ℕ) (f b : GroupRing K n) (a : Sn n → K)
    (h : ∀ g, f.coeff g = b.coeff g * a g)
    (ha : ∀ j, 2 ≤ j → j ≤ m+1 → ∀ g, a ((cycle n j)⁻¹*g) = a g) (g : Sn n) :
    (omegaAux K n m * f).coeff g = (omegaAux K n m * b).coeff g * a g := by
  induction m generalizing f b with
  | zero => rw [omegaAux,one_mul,one_mul,h]
  | succ m ih =>
    rw [omegaAux,mul_assoc,mul_assoc]
    apply ih
    · intro v
      rw [diff_coeff,diff_coeff,h,h,ha _ (by omega) (by omega),sub_mul]
    exact fun j hj hb => ha j hj (by omega)

def edge (q : K) (a b : ℕ) : K := if b < a then q else 1

/-- A descent-weighted word, using only the edges with maximum at most k. -/
def wordWeight (q : ℕ → K) (k : ℕ) (g : Sn n) : K :=
  ∏ i ∈ Ico 1 n, if peak g i ≤ k then edge (q i) (atPos g i) (atPos g (i+1)) else 1

/-- The weight of edges with maximum k in the original order. -/
def ascending (q : ℕ → K) (k : ℕ) (g : Sn n) : K :=
  ∏ i ∈ Ico 1 n, if peak g i = k then edge (q i) (atPos g i) (atPos g (i+1)) else 1

/-- The weight of those same edges with the comparison reversed. -/
def reversed (q : ℕ → K) (k : ℕ) (g : Sn n) : K :=
  ∏ i ∈ Ico 1 n, if peak g i = k then edge (q i) (atPos g (i+1)) (atPos g i) else 1

def difference (q : ℕ → K) (k : ℕ) (g : Sn n) : K := ascending q k g - reversed q k g

end
end CommutingLifts.LieVertices.Kly
