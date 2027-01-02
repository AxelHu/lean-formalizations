module
public import PrefixChoice.Walsh

/-!
# A two-weight calculation and a coset transform

Only the zero character and one nonzero weight occur. We count
zero evaluations on the punctured set, since those are the factors
that change with the radius.
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset

variable {d : ℕ}

theorem punctured {a : Word d} (ha : a ≠ 0) : ∑ x : Coord d, chi a x = -1 := by
  have hs : (∑ x ∈ univ.erase (0 : Word d), chi a x) = ∑ x : Coord d, chi a x := by
    apply sum_subtype (p := fun x : Word d => x ≠ 0)
    intro x
    simp
  have hh := sum_erase_add (f := chi a) univ (mem_univ (0 : Word d))
  rw [hs,chi_zero,orthogonal,ite_eq_right ha] at hh
  omega

theorem chi_cases (a x : Word d) : chi a x = 1 ∨ chi a x = -1 := by
  have h : x+x = 0 := by
    ext i
    change x i + x i = 0
    rcases bit_cases (x i) with h | h <;> rw [h] <;> decide
  have he := chi_add a x x
  rw [h,chi_zero] at he
  have hz : (chi a x - 1) * (chi a x + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h₁ | h₂
  · exact Or.inl (by omega)
  exact Or.inr (by omega)

theorem zeros {a : Word (d+1)} (ha : a ≠ 0) :
    (univ.filter (fun x : Coord (d+1) => chi a x = 1)).card = 2^d - 1 := by
  let s := univ.filter (fun x : Coord (d+1) => chi a x = 1)
  have he : (∑ x : Coord (d+1), chi a x) =
      2 * (s.card : ℤ) - (Fintype.card (Coord (d+1)) : ℤ) := by
    have ht (x : Coord (d+1)) : chi a x = 2 * (if chi a x = 1 then (1 : ℤ) else 0) - 1 := by
      rcases chi_cases a x with h | h <;> simp [h]
    conv_lhs => arg 2; ext x; rw [ht]
    rw [sum_sub_distrib,← mul_sum,← sum_filter]
    simp only [s,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [punctured ha,coord_count,pow_succ] at he
  have hp : 0 < 2 ^ d := by positivity
  change s.card = _
  omega

variable {I : Type*} [Fintype I] [DecidableEq I]

def check (u : I → Word d) (x : I → Bool) : Word d :=
  ∑ i, if x i then u i else 0

def block (u : I → Word d) (b : Word d) (h : I → Bool → ℤ) : ℤ :=
  ∑ x ∈ univ.filter (fun x => check u x = b), ∏ i, h i (x i)

def transformed (u : I → Word d) (h : I → Bool → ℤ) (a : Word d) :=
  ∏ i, (chi a (u i) * h i true + h i false)

theorem block_transform (u : I → Word d) (b : Word d) (h : I → Bool → ℤ) :
    (2 : ℤ)^d * block u b h = ∑ a, chi a b * transformed u h a := by
  have he (a : Word d) : transformed u h a =
      ∑ x : I → Bool, chi a (check u x) * ∏ i, h i (x i) := by
    let f (i : I) (r : Bool) := chi a (if r then u i else 0) * h i r
    have hs : transformed u h a = ∏ i, ∑ r, f i r := by
      simp [transformed,f]
    rw [hs,Fintype.prod_sum]
    exact sum_congr rfl fun x _ => by rw [check,chi_sum]; simp only [f,prod_mul_distrib]
  unfold block
  rw [sum_filter,mul_sum]
  simp_rw [he,mul_sum]
  rw [sum_comm (s := univ (α := Word d))]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [← mul_assoc,← chi_sub,← sum_mul]
  have hw : ∑ a, chi a (b - check u x) =
      if b = check u x then (2 : ℤ)^d else 0 := by
    simp_rw [chi_comm _ (b - check u x)]
    simp only [orthogonal,sub_eq_zero]
  rw [hw]
  by_cases hxb : check u x = b
  · simp [hxb]
  simp [hxb,Ne.symm hxb]

end PrefixChoice.Stencil
