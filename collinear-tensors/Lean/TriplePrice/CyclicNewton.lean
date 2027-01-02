module
public import TriplePrice.OppositeFactors

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


def newton (z : R) (g : ℕ) (Y : R) := ∏ j ∈ range g, (Y-z^j)

def divided (z : R) (g : ℕ) (b : ℕ → R) (Y : R) :=
  newton z g Y * ∏ i ∈ range (g-1), b (i+1)

theorem cyclic_cases {k i g : ℕ} (hk : k < g) (hi : i < g) :
    (k+i) % g = k+i ∨ g ≤ k+i ∧ (k+i) % g = k+i-g := by
  by_cases h : k+i < g
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · exact Or.inr ⟨by omega, (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))⟩

theorem cyclic_prod {k g : ℕ} (hk : k < g) (f : ℕ → R) :
    (∏ j ∈ range g, f j) = ∏ i ∈ range g, f ((k+i)%g) := by
  symm
  apply prod_bij (fun i _ => (k+i)%g)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro i hi j hj eq
    simp only [mem_range] at hi hj
    have hi' := cyclic_cases hk hi
    have hj' := cyclic_cases hk hj
    omega
  · intro j hj
    simp only [mem_range] at hj
    by_cases h : k ≤ j
    · refine ⟨j-k,mem_range.mpr (by omega),?_⟩
      rw [Nat.add_sub_of_le h, Nat.mod_eq_of_lt hj]
    refine ⟨g+j-k,mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  · exact fun _ _ => rfl

def step (z W : R) (g k : ℕ) (b : ℕ → R) (i : ℕ) :=
  (z^k*(1+W)-z^((k+i)%g))*b i

theorem divided_eq (z W : R) {g k : ℕ} (hk : k < g) (b : ℕ → R) :
    divided z g b (z^k*(1+W)) =
      W * (z^k * ∏ i ∈ range (g-1), step z W g k b (i+1)) := by
  cases g with
  | zero => omega
  | succ n =>
    rw [divided, newton, cyclic_prod hk, prod_range_succ']
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hk, Nat.succ_sub_one]
    unfold step
    rw [prod_mul_distrib]
    ring

variable (H : Level R) {B C w : ℝ} {z W : R} {g k : ℕ}

theorem wrap_cost (hk : k < g) {i : ℕ} (hi : i < g)
    (hz : H.ok z 0) (he : H.ok (z^g-1) B) :
    H.ok (z^k*z^i-z^((k+i)%g)) B := by
  rw [← pow_add]
  by_cases h : k+i < g
  · rw [Nat.mod_eq_of_lt h, sub_self]
    exact H.zero _
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have eq : z^(k+i) = z^(k+i-g) * z^g := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [eq, ← mul_sub_one]
  exact H.times (H.power_zero hz _) he (by simp)

theorem step_cost (hk : k < g) {i : ℕ} (hi : i < g)
    (hz : H.ok z 0) (he : H.ok (z^g-1) B) (b : ℕ → R)
    (h : (1-z^i)*b i = 1 ∧ H.ok (b i) (-C)) :
    H.ok (step z W g k b i - z^k*(1+W*b i)) (B-C) := by
  have eq : step z W g k b i - z^k*(1+W*b i) = (z^k*z^i-z^((k+i)%g))*b i := by
    unfold step
    calc
      _ = (z^k*(1+W)-z^((k+i)%g))*b i - z^k*((1-z^i)*b i+W*b i) := by rw [h.1]
      _ = _ := by ring
  rw [eq]
  exact H.mul (wrap_cost H hk hi hz he) h.2

end TriplePrice.Charged
