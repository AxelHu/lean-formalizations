module
public import PrefixChoice.RigidChannel

/-!
# Connectivity forced by the two endpoint identities
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

open Polynomial

variable {𝕜 ι : Type} [Field 𝕜] [Fintype ι]

namespace Channel

variable (T : Channel ι 𝕜)

def Edge (x z : ι) := T.rate x z ≠ 0

def Reach (x z : ι) := Relation.ReflTransGen T.Edge x z

def part (x : ι) : Finset ι := univ.filter (T.Reach x)

theorem part_iff (x y : ι) : y ∈ T.part x ↔ T.Reach x y := by
  simp [part]

theorem part_zero (x y : ι) : ∑ i ∈ T.part x, T.rate i y = 0 := by
  by_cases hy : T.Reach x y
  · calc
      _ = ∑ i ∈ T.part x, T.rate y i :=
        sum_congr rfl fun _ _ => T.equal_rate _ _
      _ = ∑ i, T.rate y i := by
        apply sum_subset (subset_univ _)
        intro i _ hi
        exact by_contra fun h => hi ((T.part_iff x i).mpr (hy.tail h))
      _ = 0 := T.rate_zero y
  apply sum_eq_zero
  intro i hi
  exact by_contra fun h => hy (((T.part_iff x i).mp hi).tail h)

variable [Infinite 𝕜]

theorem invariant (x z : ι) :
    derivative (∑ i ∈ T.part x, T.K i z) = 0 := by
  apply (mul_eq_zero.mp (show X * derivative (∑ i ∈ T.part x, T.K i z) = 0 from ?_)).resolve_left
    X_ne_zero
  rw [derivative_sum,mul_sum]
  simp_rw [← T.equation]
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  rw [← sum_mul,← map_sum,T.part_zero,map_zero,zero_mul]

variable [CharZero 𝕜]

theorem part_value (x z : ι) :
    ∑ i ∈ T.part x, eval 1 (T.K i z) = ∑ i ∈ T.part x, eval 0 (T.K i z) := by
  have h := eq_C_of_derivative_eq_zero (T.invariant x z)
  rw [← eval_finsetSum,← eval_finsetSum,h,eval_C,eval_C]

theorem connected (x z : ι) : T.Reach x z := by
  have hx : x ∈ T.part x := (T.part_iff x x).mpr .refl
  have h : (∑ i ∈ T.part x, eval 1 (T.K i z)) =
      ∑ i ∈ T.part x, eval 1 (T.K i x) := by
    rw [T.part_value,T.part_value]
    exact sum_congr rfl fun _ _ => T.uniform _ _ _
  rw [sum_eq_single_of_mem (f := fun i => eval 1 (T.K i x)) x hx (fun i _ hix => by rw [T.diag,ite_eq_right hix]),
    T.diag,ite_eq_left rfl] at h
  by_contra hn
  have hz : z ∉ T.part x := mt (T.part_iff x z).mp hn
  have he : (∑ i ∈ T.part x, eval 1 (T.K i z)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hne : i ≠ z := by rintro rfl; contradiction
    rw [T.diag,ite_eq_right hne]
  exact zero_ne_one (he.symm.trans h)

end Channel

end PrefixChoice.Rigid
