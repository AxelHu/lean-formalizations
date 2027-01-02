module
public import WeightBlocks.Sequence

/-!
# A genuinely cheap prefix for any histogram of the visible letters
At depth A, the number of bits assigned to a hit in phase i is first
counted as A J / (3 mid_i). Each of the three passes uses the same counts.
-/

@[expose] public section
namespace WeightBlocks
noncomputable section
open Finset

def newCost {h : ℕ} (J : ℕ) (t : ℕ → Triad h) (base : ℝ) : ℕ → ℝ :=
  Nat.rec base fun i y => (y + J * ((t i).first.sum : ℝ) / mid J i) / 2

def debit (J : ℕ) (N : ℝ) (P : ℕ → ℝ) (i : ℕ) : ℝ :=
  3 * (P i-N) / J

def atDepth (h : ℕ) (l : List ℕ) : ℝ := 1 + (l.length:ℝ) / (3*3^h)

variable {h J : ℕ} {x η : ℝ}

theorem newCost_ledger (t : ℕ → Triad h) (y x : ℝ) (J : ℕ) :
    Ledger J t x (debit J (3^h*x*J) (newCost J t y)) := by
  intro i hi
  have hj : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hu : mid J i ≠ 0 := by linarith only [(mid_bounds hi).1]
  have he : newCost J t y (i+1) =
      (newCost J t y i + J * ((t i).first.sum : ℝ) / mid J i) / 2 := rfl
  simp only [debit, he, gain, Triad.length_first, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

theorem rate_bound {l : List ℕ} {i : ℕ} {P : ℕ → ℝ} {u : ℝ}
    (hj : (0:ℝ) < J) (hu : 0 < u)
    (hcheap : u * (debit J (3^h*x*J) P i + 6*η) < gain (x*u) l) :
    P i + J * (l.sum:ℝ) / (3*u) < (3^h*x*J) * atDepth h l - 2*J*η := by
  have hnc : (3:ℝ)^h ≠ 0 := by positivity
  have he : (3^h*x*J)*atDepth h l = 3^h*x*J + x*J*(l.length:ℝ)/3 := by
    unfold atDepth
    field_simp
  rw [he]
  unfold gain debit at hcheap
  field_simp at hcheap ⊢
  linarith

theorem depth_le_two {t : Triad h} {l : List ℕ} (hl : l <+: itinerary t) :
    atDepth h l ≤ 2 := by
  have hh := hl.length_le
  simp only [itinerary, List.length_append, t.second_perm.length_eq, t.third_perm.length_eq,
    t.length_first] at hh
  have hb : (l.length : ℝ) ≤ 3*(3:ℝ)^h := by
    have hnat : l.length ≤ 3*3^h := by omega
    exact_mod_cast hnat
  unfold atDepth
  linarith only [(div_le_iff₀ (by positivity : (0:ℝ)<3*3^h)).mpr
    (show (l.length:ℝ) ≤ 1*(3*(3:ℝ)^h) by linarith only [hb])]

theorem cheap_prefix {M : ℕ} {E N δ : ℝ} (t : ℕ → Triad h)
    (hm : 0 < M) (hd : 3^h ∣ M)
    (hx : 1/4 ≤ x) (hy : x ≤ 1) (hn : 0 ≤ δ)
    (he : 0 ≤ E) (hN : N = 3^h*x*(2*M))
    (htotal : (∑ i ∈ range (2*M), ((t i).first.sum:ℝ)) = N+E)
    (hprice : 252*E + 324*(2*M:ℝ)*(δ*3^h) < h*((2*M)/64:ℝ)) :
    ∃ i, i < 2*M ∧ ∃ l, l <+: itinerary (t i) ∧
      newCost (2*M) t (N+E) i + (2*M)*(l.sum:ℝ)/(3*mid (2*M) i) <
        (1-δ)*N*atDepth h l := by
  have hj : (1:ℝ) ≤ (↑(2*M:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 2*M by omega)
  have hj' : (0:ℝ) < (↑(2*M:ℕ):ℝ) := by linarith
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hj
  have hn₁ : 0 ≤ δ*3^h := by positivity
  have h0 : debit (2*M) (3^h*x*(↑(2*M:ℕ):ℝ)) (newCost (2*M) t (N+E)) 0 ≤ 3*E := by
    rw [debit, div_le_iff₀ hj']
    change 3*(N+E-3^h*x*(↑(2*M:ℕ):ℝ)) ≤ 3*E*(↑(2*M:ℕ):ℝ)
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [← hN]
    nlinarith only [he, hj]
  obtain ⟨i,hi,l,hl,hh⟩ :=
    prefix_obstruction hm hd hx hy hn₁ (newCost_ledger t (N+E) x (2*M)) (by
      rw [htotal, ← hN]
      linarith only [h0,hprice,mul_le_mul_of_nonneg_right hj hn₁])
  refine ⟨i,hi,l,hl,?_⟩
  have hu : 0 < mid (2*M) i := by linarith only [(mid_bounds hi).1]
  have hh' := rate_bound hj' hu hh
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hh'
  rw [← hN] at hh'
  have hN₀ : 0 ≤ N := by
    rw [hN]
    have hx₀ : 0 ≤ x := by linarith
    positivity
  have hN₁ : N ≤ 3^h * (2*M:ℝ) := by
    rw [hN, mul_right_comm]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy
      (by positivity : (0:ℝ) ≤ 3^h * (2*M:ℝ))
  linarith only [hh', mul_le_mul_of_nonneg_left (depth_le_two hl)
    (mul_nonneg hn hN₀), mul_le_mul_of_nonneg_left hN₁ hn]

end
end WeightBlocks
