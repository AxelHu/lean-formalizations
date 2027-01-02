module
public import CantorModuli.Prepaid
public import CantorModuli.Feasible

/-!
# Averaging one generation

Weak capacity constraints suffice because the optimal reward is monotone.
No assumption on the labels or the numbering of children is used.
-/

@[expose] public section
namespace CantorModuli
open scoped Classical
open Finset

theorem Rule.split_mono (d : Rule) (i : ℕ) {x y : ℕ} (h : x ≤ y) :
    d.split x i ≤ d.split y i := by
  have hm := Nat.mul_le_mul_left d.src h
  have hl : d.low x ≤ d.low y := Nat.div_le_div_right hm
  by_cases h' : d.low x = d.low y
  · have hx := d.total x
    rw [h'] at hx
    have he : d.extra x ≤ d.extra y := by have := d.total y; omega
    unfold split
    split_ifs <;> omega
  rcases d.one_of_two x i with he | he <;>
    rcases d.one_of_two y i with hd | hd <;> omega

theorem best_mono (rs : List Rule) : Monotone (best occupied rs) := by
  intro x y h
  induction rs generalizing x y with
  | nil => simp only [best,occupied]; split_ifs <;> norm_num; omega
  | cons d t ih =>
    exact d.mean_mono fun i _ => ih (d.split_mono i h)

theorem Rule.weak (d : Rule) (rs : List Rule) {v : ℕ → ℕ} {x : ℕ}
    (hv : ∑ i ∈ range d.dst, v i ≤ d.src*x) :
    ∑ i ∈ range d.dst, best occupied rs (v i) ≤
      (d.dst:ℚ) * best occupied (d::rs) x := by
  let e := d.src*x - ∑ i ∈ range d.dst, v i
  let w i := v i + if i = 0 then e else 0
  have hw : ∑ i ∈ range d.dst, w i = d.src*x := by
    simp only [w, sum_add_distrib,sum_ite_eq',mem_range,ite_eq_left d.hdst]
    exact Nat.add_sub_of_le hv
  have he : d.mean (fun i => best occupied rs (v i)) ≤ best occupied (d::rs) x :=
    (d.mean_mono (g := fun i => best occupied rs (w i))
      (fun _ _ => best_mono _ (Nat.le_add_right _ _))).trans
      (d.maximal (best_concave occupied_concave rs) hw)
  rw [mul_comm]
  exact (div_le_iff₀ d.pos).mp he

theorem Rule.full (d : Rule) (rs : List Rule) (x : ℕ) :
    ∑ i ∈ range d.dst, best occupied rs (d.split x i) =
      (d.dst:ℚ) * best occupied (d::rs) x := by
  rw [mul_comm]
  exact (div_eq_iff d.pos.ne').mp rfl

namespace Tree
variable {T : Forest} {q : ℕ → ℕ} (r : Regular T q)
variable {V : Type*} [AddCommMonoid V] {i : ℕ}

include r

/-- Local form of summation over one target generation. -/
theorem Regular.branch (u : T.vertex i) (f : T.vertex (i+1) → V) :
    ∑ w ∈ T.below u, f w = ∑ j : Fin (q i), f (r.step i (u,j)) := by
  rw [Forest.below,sum_filter,← (r.step i).sum_comp,Fintype.sum_prod_type]
  simp only [r.proj]
  rw [sum_eq_single u]
  · simp
  · intro x _ hx
    simp [hx]
  exact fun h => False.elim (h (mem_univ u))

theorem Regular.generation (f : T.vertex (i+1) → V) :
    ∑ w, f w = ∑ u : T.vertex i, ∑ w ∈ T.below u, f w := by
  simp_rw [r.branch]
  rw [← (r.step i).sum_comp,Fintype.sum_prod_type]

theorem Regular.count (i : ℕ) :
    Fintype.card (T.vertex (i+1)) = Fintype.card (T.vertex i) * q i := by
  rw [← Fintype.card_congr (r.step i),Fintype.card_prod,Fintype.card_fin]

end Tree
end CantorModuli
