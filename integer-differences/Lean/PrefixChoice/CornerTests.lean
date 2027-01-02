module
public import PrefixChoice.HammingRule

/-!
# The parity of an evaluation at a corner

For a target corner y the affine factor is x on a one bit and
x-1 on a zero bit. Its highest coefficient is always one. Its
value is odd precisely at the chosen parity.
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset
open scoped Classical

variable {I R : Type} [Fintype I] [Fintype R]
  {c : R → ℤ} {p : R → I → ℤ} {D : ℤ}

def shift (y : Bool) : ℤ := if y then 0 else -1

def centre (p : I → ℤ) (i : I) := decide (p i % 2 = 1)

def miss (x y : I → Bool) := univ.filter fun i => x i ≠ y i

def test (p : I → ℤ) (y : I → Bool) := ∏ i, (shift (y i) + p i)

omit [Fintype I] in
theorem even_factor (p : I → ℤ) (y : I → Bool) (i : I) :
    2 ∣ shift (y i) + p i ↔ centre p i ≠ y i := by
  cases hy : y i <;> simp [shift,centre,Int.dvd_iff_emod_eq_zero]
  omega

theorem cost_dvd (p : I → ℤ) (y : I → Bool) :
    2 ^ (miss (centre p) y).card ∣ test p y := by
  let a := miss (centre p) y
  refine dvd_trans ?_ (prod_dvd_prod_of_subset a univ
    (fun i => shift (y i) + p i) (subset_univ _))
  rw [← prod_const]
  exact prod_dvd_prod_of_dvd _ _ fun i hi => (even_factor p y i).mpr (mem_filter.mp hi).2

theorem parity (c : ℤ) (p : I → ℤ) (y : I → Bool) :
    ¬2 ∣ c * test p y ↔ ¬2 ∣ c ∧ centre p = y := by
  constructor
  · intro h
    refine ⟨fun hd => h (dvd_mul_of_dvd_left hd _),funext (fun i => ?_)⟩
    by_contra hn
    have hi := (even_factor p y i).mpr hn
    exact h (dvd_mul_of_dvd_right (hi.trans
      (dvd_prod_of_mem (fun j => shift (y j) + p j) (mem_univ i))) _)
  rintro ⟨hc,he⟩
  rw [← even_iff_two_dvd,Int.not_even_iff_odd] at hc ⊢
  refine hc.mul (prod_induction _ Odd (fun _ _ => Odd.mul) odd_one ?_)
  intro i _
  rw [← Int.not_even_iff_odd,even_iff_two_dvd,even_factor,he]
  simp

theorem Correct.eval (h : Correct c p D) (y : I → Bool) :
    ∑ r, c r * test (p r) y = D := by
  simpa [test] using h (fun i => shift (y i)) (fun _ => 1)

theorem Correct.sibling (h : Correct c p D) (hd : 2 ∣ D) {r : R} (hc : ¬2 ∣ c r) :
    ∃ s, s ≠ r ∧ ¬2 ∣ c s ∧ centre (p s) = centre (p r) := by
  let y := centre (p r)
  let w := fun s => c s * test (p s) y
  by_contra hn
  have he : 2 ∣ ∑ s ∈ univ.erase r, w s := by
    apply dvd_sum
    intro s hs
    by_contra hb
    exact hn ⟨s,(mem_erase.mp hs).1,(parity _ _ _).mp hb⟩
  have htotal : 2 ∣ (∑ s ∈ univ.erase r, w s) + w r := by
    rw [sum_erase_add _ _ (mem_univ r)]
    exact (h.eval y).symm ▸ hd
  exact (parity _ _ _).mpr ⟨hc,rfl⟩ ((dvd_add_right he).mp htotal)

theorem Correct.close (h : Correct c p D) {v : ℕ} (hd : ¬2^(v+1) ∣ D)
    (y : I → Bool) :
    ∃ r, (miss (centre (p r)) y).card ≤ v ∧
      (2 ∣ c r → (miss (centre (p r)) y).card < v) := by
  by_contra! hn
  apply hd
  rw [← h.eval y]
  apply dvd_sum
  intro r _
  have hr := cost_dvd (p r) y
  rcases le_or_gt (miss (centre (p r)) y).card v with he | he
  · obtain ⟨hc,hv⟩ := hn r he
    rw [pow_succ',← le_antisymm he hv]
    exact mul_dvd_mul hc hr
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ he).trans hr) _

end PrefixChoice.Stencil
