import WordComponents.SquareLift
import WordComponents.SquareLaplace
import WordComponents.PairRates
import MahlerCurves.Comparison

/-! Transfer the lattice inequality to the fair two-bit alphabet.
The finite comparison also applies to any joint word law, with
its actual relative entropy with respect to the fair law. -/

noncomputable section
namespace WordComponents
open Polynomial MahlerCurves
open scoped Polynomial RealInnerProductSpace
variable {n : ℕ} {a t b : ℝ} {p : ℤ[X]}

open Filter
open scoped Topology
variable {Z : Region}

theorem square_disps (V : Submodule ℤ (Plane n)) :
    ∀ v ∈ disps (observe {(a,t)}) (fun w => out V (square w)),
      v ∈ high (out V) (kernel n a t) := by
  intro v hv
  obtain ⟨i,j,hij,rfl⟩ := in_disps hv
  have h : readAt a t i = readAt a t j :=
    congrFun hij ⟨(a,t),Set.mem_singleton _⟩
  exact (high_mem _ _ _).mpr ⟨_,square_rel.mp h,map_sub _ _ _⟩

theorem SquareLift.upper (h : SquareLift a t Z) (hi : LatticeInput)
    {q : PairWord n → ℝ} (hq : Law q) :
    entropy q (observe Z) - entropy q (observe {(a,t)}) ≤
      KL q fair + (n:ℝ) * errorTerm a := by
  apply end_bound
  intro P hP c hc hc'
  obtain ⟨V,hV⟩ := (kernel_integral n a t).optimum hc
  have h₁ := hi.ceiling hc _ (hV.stable (kernel_integral n a t) hc) _
    (square_disps (a := a) (t := t) V)
  have h₂ := ((square_laplace n).project V).comparison (observe {(a,t)}) hq
    fair_law (fun i _ => fair_pos i) h₁
  refine le_trans (sub_le_sub ?_ le_rfl) h₂
  exact hq.entropy_mono fun i j he => h.refine hP hc hc' hV i j (Prod.mk.inj he).2

theorem SquareLift.finite (h : SquareLift a t Z) (hi : LatticeInput) (n : ℕ) :
    0 ≤ H Z n - H {(a,t)} n ∧ H Z n - H {(a,t)} n ≤ (n:ℝ) * errorTerm a := by
  constructor
  · apply sub_nonneg.mpr
    apply info_mono
    intro i j he
    funext z
    obtain ⟨z,hz⟩ := z
    obtain rfl : z = (a,t) := hz
    exact congrFun he ⟨_,h.through⟩
  · simpa only [H,info,KL,sub_self,mul_zero,Finset.sum_const_zero,zero_add] using
      h.upper hi (n := n) fair_law

theorem SquareLift.rate_bound (h : SquareLift a t Z) (hi : LatticeInput) :
    0 ≤ rate Z - rate {(a,t)} ∧ rate Z - rate {(a,t)} ≤ errorTerm a := by
  have ht := (rate_limit Z).sub (rate_limit {(a,t)})
  constructor
  · apply ge_of_tendsto ht
    filter_upwards with n
    rw [← sub_div]
    exact div_nonneg (h.finite hi n).1 (Nat.cast_nonneg _)
  · apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← sub_div,div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
    exact (h.finite hi n).2

end WordComponents
