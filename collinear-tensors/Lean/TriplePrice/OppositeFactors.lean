module
public import TriplePrice.RealFiltration
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Parity

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


/-- Error exponent in the normalized product, before multiplying by W. -/
def gain (B C w : ℝ) := min (B-C) (min w (2*(w-C)))

theorem gain_nonneg {B C w : ℝ} (hc : 0 ≤ C) (hb : 2*C ≤ B) (hw : C ≤ w) :
    0 ≤ gain B C w :=
  le_min (by linarith) (le_min (by linarith) (by linarith))

theorem reciprocal_sum {x y b d : R} (hx : (1-x)*b = 1) (hy : (1-y)*d = 1) :
    b+d = 1 + (1-x*y)*b*d := by
  calc
    b+d = b*((1-y)*d) + d*((1-x)*b) := by rw [hx,hy]; ring
    _ = ((1-x)*b)*((1-y)*d) + (1-x*y)*b*d := by ring
    _ = _ := by rw [hx,hy,one_mul]

variable (H : Level R) {B C w : ℝ}

theorem opposite {x y b d W : R} (hx : (1-x)*b = 1) (hy : (1-y)*d = 1)
    (hb : H.ok b (-C)) (hd : H.ok d (-C))
    (hxy : H.ok (1-x*y) B) (h : 2*C ≤ B) (hw : H.ok W w) :
    H.ok ((1+W*b)*(1+W*d)-1) (gain B C w) := by
  have hi : H.ok (b+d) 0 := by
    rw [reciprocal_sum hx hy]
    exact H.add H.one (H.times (H.mul hxy hb) hd (by linarith))
  rw [show (1+W*b)*(1+W*d)-1 = W*(b+d)+(W*b)*(W*d) by ring]
  apply H.add
  · exact H.times hw hi (by rw [add_zero]; exact (min_le_of_right_le (min_le_left ..)))
  · exact H.times (H.mul hw hb) (H.mul hw hd)
      (min_le_of_right_le (min_le_of_right_le (by linarith)))

theorem paired_indices (f : ℕ → R) (n : ℕ) :
    ∏ i ∈ range (2*n), f (i+1) =
      ∏ i ∈ range n, f (i+1) * f (2*n-i) := by
  conv_lhs => rw [two_mul, prod_range_add]
  rw [prod_mul_distrib, ← prod_range_reflect (fun i => f (n+i+1)) n]
  apply congrArg (fun z => (∏ i ∈ range n, f (i+1)) * z)
  refine prod_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  rw [show n+(n-1-i)+1 = 2*n-i by omega]

/-- Cancellation in the original filtered ring, with no residue field
or hypothesis about harmonic sums. -/
theorem paired_product {z W : R} {g : ℕ} (hg : Odd g)
    (b : ℕ → R) (hi : ∀ i, 0 < i → i < g → (1-z^i)*b i = 1 ∧ H.ok (b i) (-C))
    (he : H.ok (z^g-1) B) (hc : 0 ≤ C) (h : 2*C ≤ B)
    (hw : C ≤ w) (hy : H.ok W w) :
    H.ok ((∏ i ∈ range (g-1), (1+W*b (i+1)))-1) (gain B C w) := by
  obtain ⟨n,rfl⟩ := hg
  rw [Nat.add_sub_cancel, paired_indices (fun i => 1+W*b i)]
  apply H.near_prod (gain_nonneg hc h hw)
  intro i hit
  rw [mem_range] at hit
  obtain ⟨hx,hb⟩ := hi (i+1) (by omega) (by omega)
  obtain ⟨hx',hb'⟩ := hi (2*n-i) (by omega) (by omega)
  apply opposite H hx hx' hb hb' _ h hy
  rw [← pow_add, show i+1+(2*n-i) = 2*n+1 by omega]
  simpa using H.neg he

end TriplePrice.Charged
