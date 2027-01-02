module
public import TriplePrice.Pinning

/-!
# From the corners to every prefix in an adelic comparison

Here the matrices have already supplied the local exterior inequalities,
and semistability has supplied degree inequalities on single slope grades.
Only final segments in the source grades and initial segments in the target
grades occur. No inequality is assumed for a partial tie of the differences.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Corner

open Finset
open scoped Classical
variable {J V R : Type*} [Fintype J] [LinearOrder J] [Fintype V]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def lower (d : J → R) (t : R) : Finset J := univ.filter (fun j => d j ≤ t)

/-- A hinge at the *local sum's* kth entry recovers the prefix. This also
works when that entry has multiplicity, and uses no interpolation weights. -/
theorem fill_ties (x d : J → R) (hx : Monotone x)
    (h : ∀ t, ∑ i ∈ lower d t, x i ≤ ∑ i ∈ lower d t, d i) (k : J) :
    Pin.initialSum x k ≤ Pin.initialSum d k := by
  let t := x k
  have h0 : ∑ j, max (t - d j) 0 ≤ ∑ j, max (t - x j) 0 := by
    calc
      _ = ∑ j ∈ lower d t, (t - d j) := by
        unfold lower
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases hj : d j ≤ t
        · rw [ite_eq_left hj, max_eq_left (sub_nonneg.mpr hj)]
        · rw [ite_eq_right hj, max_eq_right (sub_nonpos.mpr (le_of_not_ge hj))]
      _ ≤ ∑ j ∈ lower d t, (t - x j) := by
        rw [sum_sub_distrib, sum_sub_distrib]
        exact sub_le_sub le_rfl (h t)
      _ ≤ _ := by
        unfold lower
        rw [sum_filter]
        apply sum_le_sum
        intro j _
        split
        · exact le_max_left _ _
        · exact le_max_right _ _
  let z := ∑ j : J, if j ≤ k then t else 0
  have lower_x : ∑ j, max (t - x j) 0 = z - Pin.initialSum x k := by
    unfold z Pin.initialSum
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ≤ k
    · rw [ite_eq_left hj, ite_eq_left hj, max_eq_left (sub_nonneg.mpr (hx hj))]
    · rw [ite_eq_right hj, ite_eq_right hj, sub_zero, max_eq_right (sub_nonpos.mpr (hx (le_of_not_ge hj)))]
  have lower_d : z - Pin.initialSum d k ≤ ∑ j, max (t - d j) 0 := by
    unfold z Pin.initialSum
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    by_cases hj : j ≤ k
    · rw [ite_eq_left hj, ite_eq_left hj]
      exact le_max_left _ _
    · rw [ite_eq_right hj, ite_eq_right hj, sub_zero]
      exact le_max_right _ _
  rw [lower_x] at h0
  linarith only [lower_d, h0]

def fibre (a b : J → R) (u t : R) : Finset J :=
  univ.filter fun j => a j = u ∧ b j ≤ t

def mean (w : V → R) (s : V → J → R) (j : J) : R := ∑ v, w v * s v j

omit [LinearOrder J] [Fintype J] [LinearOrder R] [IsStrictOrderedRing R] in
theorem mean_sum (w : V → R) (s : V → J → R) (S : Finset J) :
    ∑ j ∈ S, mean w s j = ∑ v, w v * ∑ j ∈ S, s v j := by
  unfold mean
  simp only [mul_sum]
  rw [sum_comm]

omit [LinearOrder J] in
theorem group_grades (a b x y : J → R)
    (h : ∀ u t, ∑ j ∈ fibre a b u t, x j ≤ ∑ j ∈ fibre a b u t, y j)
    (t : R) :
    ∑ j ∈ lower (fun i => b i - a i) t, x j ≤
      ∑ j ∈ lower (fun i => b i - a i) t, y j := by
  let S := lower (fun i => b i - a i) t
  have hm : ∀ i ∈ S, a i ∈ univ.image a := fun i _ => mem_image_of_mem a (mem_univ i)
  rw [← sum_fiberwise_of_maps_to hm x, ← sum_fiberwise_of_maps_to hm y]
  apply sum_le_sum
  intro u _
  have heq : S.filter (fun j => a j = u) = fibre a b u (t + u) := by
    unfold S lower fibre
    rw [filter_filter]
    apply filter_congr
    intro i _
    rw [and_comm]
    by_cases hi : a i = u
    · simp [hi]
    · simp [hi]
  rw [heq]
  exact h _ _

/-- Sorted local lists, one local exterior inequality at each whole tie
cut, and semistable degree tests per single grade suffice for every prefix.
The order on J enumerates the global differences increasingly. -/
theorem adelic_prefixes (w : V → R) (s f g : V → J → R) (a b : J → R)
    (hw : ∀ v, 0 ≤ w v) (hs : ∀ v, Monotone (s v))
    (hexterior : ∀ v t,
      ∑ j ∈ lower (fun i => b i - a i) t, s v j ≤
      ∑ j ∈ lower (fun i => b i - a i) t, (g v j - f v j))
    (hsource : ∀ u t,
      ∑ i ∈ fibre a b u t, a i ≤ ∑ i ∈ fibre a b u t, mean w f i)
    (htarget : ∀ u t,
      ∑ i ∈ fibre (fun j => -b j) (fun j => -a j) u t, mean w g i ≤
      ∑ i ∈ fibre (fun j => -b j) (fun j => -a j) u t, b i) (k : J) :
    Pin.initialSum (mean w s) k ≤ Pin.initialSum (fun i => b i - a i) k := by
  have hm : Monotone (mean w s) := by
    intro i j h
    exact sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hs v h) (hw v))
  apply fill_ties _ _ hm
  intro t
  have lo := group_grades a b a (mean w f) hsource t
  have hi := group_grades (fun j => -b j) (fun j => -a j) (mean w g) b htarget t
  simp only [neg_sub_neg] at hi
  rw [sum_sub_distrib]
  refine le_trans ?_ (sub_le_sub hi lo)
  rw [mean_sum, mean_sum, mean_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro v _
  rw [← mul_sub, ← sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (hexterior v t) (hw v)

end TriplePrice.Corner
