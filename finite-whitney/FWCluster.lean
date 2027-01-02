import FWPotential

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Real
variable {X : Type*} [MetricSpace X] {S : Finset X} {A : Set X}
  {t u B : ℝ} {a : X}

/-- The product test includes the possibility that the anchor is a node. -/
theorem cluster_of_products [DecidableEq X]
    (ht : 1 ≤ t) (hu : t ≤ u) (hB : 0 ≤ B)
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ exp (-1))
    (ha : a ∈ A) (hs : ∀ x ∈ S, x ∈ A)
    (mass : ∏ x ∈ S, max (exp (-t)) (dist a x) ≤ exp (-u))
    (rows : ∀ b ∈ S, exp (-(B * u)) ≤ ∏ x ∈ S.erase b, dist x b) :
    Cluster A a t u (B+1) S := by
  refine ⟨ht,hu,by linarith,hd,ha,hs,?_,?_⟩
  · have hx (x : X) (_ : x ∈ S) : 0 < max (exp (-t)) (dist a x) :=
      (exp_pos _).trans_le (le_max_left _ _)
    have hp := Real.log_le_log (prod_pos hx) mass
    rw [Real.log_prod (fun x h => (hx x h).ne'), Real.log_exp] at hp
    simp only [depth, sum_neg_distrib]
    linarith
  · intro b hb
    have hx (x : X) (h : x ∈ S.erase b) : 0 < dist x b :=
      dist_pos.mpr (mem_erase.mp h).1
    have hp := Real.log_le_log (exp_pos _) (rows b hb)
    rw [Real.log_prod (fun x h => (hx x h).ne'), Real.log_exp] at hp
    have hs' : ∑ x ∈ S.erase b, depth u x b ≤ ∑ x ∈ S.erase b, -Real.log (dist x b) :=
      sum_le_sum (fun x h => neg_le_neg
        (Real.log_le_log (hx x h) (le_max_right (exp (-u)) (dist x b))))
    rw [sum_neg_distrib] at hs'
    rw [← sum_erase_add _ _ hb]
    linarith [depth_le u b b]

variable {ι : Type*} [Fintype ι] {z : ι → X}

/-- Below the clipping threshold no pole was clipped. -/
theorem remove_clipping (ht : 1 ≤ t) (hd : ∀ i, dist a (z i) ≤ exp (-1))
    (hs : ∑ i, depth t a (z i) < t) :
    exp (-t) < ∏ i, dist a (z i) := by
  have hg (i : ι) : exp (-t) < dist a (z i) := by
    by_contra! hi
    have hsmall := (single_le_sum (s := univ) (f := fun j => depth t a (z j))
      (fun j _ => zero_le_one.trans (depth_min ht (hd j))) (mem_univ i)).trans_lt hs
    simp [depth, max_eq_left hi] at hsmall
  have hp (i : ι) : 0 < dist a (z i) := (exp_pos _).trans (hg i)
  simp only [depth, max_eq_right (hg _).le, sum_neg_distrib] at hs
  have hl := Real.exp_lt_exp.mpr (show -t < ∑ i, Real.log (dist a (z i)) by linarith)
  simpa only [Real.exp_sum, Real.exp_log (hp _)] using hl

end FiniteWhitney
