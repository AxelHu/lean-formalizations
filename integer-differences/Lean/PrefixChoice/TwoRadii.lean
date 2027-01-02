module
public import PrefixChoice.Syndrome

/-!
# Signed integral evaluation at two radii

The transform is calculated for arbitrary input and direction
vectors over the integers. Thus the result applies entry by entry
to tensor products with different alphabets in different positions.
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset

variable {I : Type*}

def radial (a : ℤ) (v e : I → ℤ) (i : I) (b : Bool) : ℤ :=
  if b then v i + (1 + a) * e i else -v i + a * e i

variable {d : ℕ} {v e : Coord (d+1) → ℤ}

def columns (x : Coord d) : Word d := x.val

theorem nontrivial_factor {a : Word (d+1)} (ha : a ≠ 0) (z : ℤ) :
    transformed columns (radial z v e) a =
      (1 + 2*z)^(2^d-1) * transformed columns (radial 0 v e) a := by
  let r (x : Coord (d+1)) := if chi a x = 1 then 1 + 2*z else 1
  have hp : ∏ x, r x = (1+2*z)^(2^d-1) := by
    unfold r
    rw [← prod_filter,prod_const,zeros ha]
  rw [← hp,transformed,transformed,← prod_mul_distrib]
  apply prod_congr rfl
  intro x _
  rcases chi_cases a x with h | h <;> simp [columns,radial,r,h] <;> ring

theorem constant_factor (z : ℤ) :
    transformed columns (radial z v e) 0 =
      (1+2*z)^(2^(d+1)-1) * ∏ i, e i := by
  have h (i : Coord (d+1)) :
      chi 0 (columns i) * radial z v e i true + radial z v e i false = (1+2*z)*e i := by
    simp [radial]
    ring
  unfold transformed
  simp only [h,prod_mul_distrib,prod_const,card_univ,coord_count]

def stencil (j : Word (d+1)) (z : ℤ) (v e : Coord (d+1) → ℤ) : ℤ :=
  block columns j (radial z v e)

theorem signed_sum (v e : Coord (d+1) → ℤ) :
    ∑ j : Word (d+1), stencil j 0 v e = ∏ i, e i := by
  unfold stencil block
  rw [sum_fiberwise _ (check columns) (fun x => ∏ i, radial 0 v e i (x i))]
  rw [← Fintype.prod_sum]
  exact prod_congr rfl fun i _ => by simp [radial]

theorem hamming_radii (j : Word (d+1)) (z : ℤ) (v e : Coord (d+1) → ℤ) :
    (2 : ℤ)^(d+1) * (stencil j z v e - (1+2*z)^(2^d-1) * stencil j 0 v e) =
    ((1+2*z)^(2^d-1) * ((1+2*z)^(2^d) - 1)) * ∏ i, e i := by
  let A := (1+2*z)^(2^d-1)
  unfold stencil
  rw [mul_sub,mul_left_comm _ A,block_transform,block_transform,mul_sum,← sum_sub_distrib]
  rw [sum_eq_single_of_mem 0 (mem_univ (0 : Word (d+1)))]
  · have hp : 0 < 2 ^ d := by positivity
    have he : 2^(d+1)-1 = 2^d-1 + (2^d : ℕ) := by rw [pow_succ]; omega
    rw [zero_chi,constant_factor,constant_factor,he,pow_add,pow_add]
    simp only [mul_zero,add_zero,one_pow]
    ring
  intro a _ ha
  rw [nontrivial_factor ha z]
  ring

theorem coset_size (j : Word (d+1)) :
    2^(d+1) * (univ.filter (fun x => check columns x = j)).card =
      2^(2^(d+1)-1) := by
  let u : Coord (d+1) → Bool → ℤ := fun _ _ => 1
  have h := block_transform columns j u
  rw [sum_eq_single_of_mem 0 (mem_univ (0 : Word (d+1)))] at h
  · have he : transformed columns u 0 = 2^(2^(d+1)-1) := by
      simp only [transformed,zero_chi,u,mul_one,one_add_one_eq_two,prod_const,
        card_univ,coord_count]
    rw [he,zero_chi,one_mul] at h
    simp only [block,u,prod_const_one,sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  intro a _ ha
  have ht : ∃ x : Coord (d+1), chi a x = -1 := by
    by_contra! hn
    have hp := punctured ha
    simp_rw [fun x : Coord (d+1) => (chi_cases a x).resolve_right (hn x)] at hp
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hp
    omega
  obtain ⟨x,hx⟩ := ht
  apply mul_eq_zero_of_right
  exact prod_eq_zero (mem_univ x) (by simp [columns,u,hx])

end PrefixChoice.Stencil
