module
public import PrefixChoice.HalfRank

/-!
# Arbitrary product-vector tables

Each target word has its own two terminal integer vectors per row. Neither
terminal vector is required to be a coordinate vector.
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset
open scoped Classical

variable {R S X I : Type} [Fintype R] [Fintype S] [Fintype X] [Fintype I]

def column (f : I → X → ℤ) (x : I → X) := ∏ i, f i (x i)

def Table (f : R → I → X → ℤ) (t : I → X) (u v : R → S → ℤ) (b : ℤ) : Prop :=
  ∀ x, Decode u v (fun r => column (f r) x) (if t = x then b else 0)

def value (f w : I → X → ℤ) := ∏ i, f i ⬝ᵥ w i

def fails (f w : I → X → ℤ) := univ.filter fun i => 2 ∣ f i ⬝ᵥ w i

def alive (f : I → X → ℤ) := ∀ i, ∃ x, ¬2 ∣ f i x

def exposed (f w : I → X → ℤ) := alive f ∧ (fails f w).card ≤ 1

theorem value_column (f w : I → X → ℤ) :
    value f w = ∑ x : I → X, column w x * column f x := by
  simp only [value,dotProduct,Fintype.prod_sum,column,prod_mul_distrib,mul_comm]

omit [Fintype S] in
theorem Table.contract {f : R → I → X → ℤ} {t : I → X} {u v : R → S → ℤ} {b : ℤ}
    (h : Table f t u v b) (w : I → X → ℤ) :
    Decode u v (fun r => value (f r) w) (b * column w t) := by
  intro i j
  simp only [value_column,sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ x : I → X, column w x * (∑ r, column (f r) x * u r i * v r j) := by
      simp only [mul_sum,mul_assoc]
    _ = _ := by
      simp_rw [h _ i j]
      by_cases he : i = j <;> simp [he,mul_ite,mul_comm]

theorem value_fails (f w : I → X → ℤ) :
    2 ^ (fails f w).card ∣ value f w := by
  refine dvd_trans ?_ (prod_dvd_prod_of_subset (fails f w) univ
    (fun i => f i ⬝ᵥ w i) (subset_univ _))
  rw [← prod_const]
  exact prod_dvd_prod_of_dvd _ _ fun i hi => (mem_filter.mp hi).2

theorem value_odd (f w : I → X → ℤ) :
    ¬2 ∣ value f w ↔ ∀ i, ¬2 ∣ f i ⬝ᵥ w i := by
  simp only [← parity_zero,value,Int.cast_prod,ne_eq,prod_ne_zero_iff,mem_univ,forall_true_left]

theorem value_alive {f w : I → X → ℤ} (h : ¬2 ∣ value f w) : alive f := by
  intro i
  by_contra! he
  exact ((value_odd _ _).mp h i) (dvd_sum fun x _ => dvd_mul_of_dvd_left (he x) _)

theorem expose_one [Nonempty I] {f w : I → X → ℤ} :
    exposed f w ↔ ∃ (i : I) (y : X → ℤ), ¬2 ∣ value f (Function.update w i y) := by
  constructor
  · rintro ⟨ha,hf⟩
    obtain ⟨i,hi⟩ := card_le_one_iff_subset_singleton.mp hf
    obtain ⟨x,hx⟩ := ha i
    refine ⟨i,(fun z => if x = z then 1 else 0),(value_odd _ _).mpr ?_⟩
    intro j
    by_cases he : j = i
    · subst j
      simpa [dotProduct,mul_ite] using hx
    rw [Function.update_of_ne he]
    intro hb
    exact he (mem_singleton.mp (hi (mem_filter.mpr ⟨mem_univ _,hb⟩)))
  rintro ⟨i,y,h⟩
  refine ⟨value_alive h,card_le_one_iff_subset_singleton.mpr ⟨i,?_⟩⟩
  intro j hj
  apply mem_singleton.mpr
  by_contra he
  have hh := (value_odd _ _).mp h j
  rw [Function.update_of_ne he] at hh
  exact hh (mem_filter.mp hj).2

end PrefixChoice.Stencil
