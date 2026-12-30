import RankLists

/-! A basis-free statement of the inverse calculation. A ticket is
the pair of separate costs of one independent set and its cardinality.
The dimension is the infimum over prices of upper bounds for the
adjusted ticket values. Empty and parallel columns are allowed. -/

noncomputable section
namespace FlagRecovery.Probe
open Greedy

structure Budget where
  point : ℝ
  flag : ℝ
  first : 0 ≤ point
  second : 0 ≤ flag

def Budget.weigh (a : Budget) (s : ℝ) := a.point + s*a.flag

def free : Budget := ⟨0,0,le_rfl,le_rfl⟩

structure Menu where
  allowed : Budget → ℕ → Prop
  empty : allowed free 0
  limit : ℕ
  bounded : ∀ a k, allowed a k → k ≤ limit

namespace Menu

def offers (M : Menu) (a : Budget) : Set ℝ :=
  {y | ∃ A B : ℝ, 0 ≤ A ∧ A ≤ B ∧ ∀ z n, M.allowed z n →
      (n : ℝ) + A*(a.point-z.point) + B*(a.flag-z.flag) ≤ y}

def dim (M : Menu) (a : Budget) := sInf (M.offers a)

variable (M : Menu) (a : Budget)

theorem rank_offer : (M.limit : ℝ) ∈ M.offers a := by
  refine ⟨0,0,le_rfl,le_rfl,?_⟩
  intro z n ok
  simpa using (Nat.cast_le (α := ℝ)).mpr (M.bounded z n ok)

theorem bounded_below : BddBelow (M.offers a) := by
  refine ⟨0,?_⟩
  rintro y ⟨A,B,h,g,all⟩
  have p := all _ _ M.empty
  simp only [free, Nat.cast_zero, zero_add, sub_zero] at p
  exact (add_nonneg (mul_nonneg h a.first) (mul_nonneg (h.trans g) a.second)).trans p

theorem below {y : ℝ} (h : y ∈ M.offers a) : M.dim a ≤ y :=
  csInf_le (M.bounded_below a) h

theorem above {y : ℝ} (h : ∀ t ∈ M.offers a, y ≤ t) : y ≤ M.dim a :=
  le_csInf ⟨_, M.rank_offer a⟩ h

theorem obtain_rank {k : ℕ} (ok : M.allowed a k) : (k : ℝ) ≤ M.dim a := by
  apply M.above
  rintro y ⟨A,B,_,_,h⟩
  simpa only [sub_self,mul_zero,add_zero] using h _ _ ok

/-- The numerical facts supplied by the sorted independent prefix.
K consists of the accepted columns up to a chosen rank. Ties may
continue into L. -/
structure Prefix (M : Menu) (s t : ℝ) (K L : List ℝ) where
  slope : 1 ≤ s
  threshold : 0 < t
  sorted : Ordered (K ++ L)
  low : ∀ x ∈ K, x ≤ t
  high : ∀ x ∈ L, t ≤ x
  chosen : Budget
  good : M.allowed chosen K.length
  exact_cost : chosen.weigh s = K.sum
  dominates : ∀ z k, M.allowed z k → ∃ R : List ℝ,
    Ordered R ∧ R.length = k ∧ R.sum = z.weigh s ∧
    ∀ x, count R x ≤ count (K ++ L) x

namespace Prefix
variable {M : Menu} {s t : ℝ} {K L : List ℝ} (p : Prefix M s t K L)
include p

theorem support {z : Budget} {n : ℕ} (ok : M.allowed z n) :
    K.sum + ((n : ℝ) - K.length)*t ≤ z.weigh s := by
  obtain ⟨R,h,rfl,e,d⟩ := p.dominates _ _ ok
  exact (supporting_cost p.sorted h d p.low p.high).trans_eq e

theorem cut (a : Budget) :
    M.dim a ≤ (K.length : ℝ) + (a.weigh s - K.sum)/t := by
  apply M.below
  refine ⟨1/t,s/t,div_nonneg zero_le_one p.threshold.le,
    div_le_div_of_nonneg_right p.slope p.threshold.le,?_⟩
  intro z n ok
  have v := p.support ok
  unfold Budget.weigh at v ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
  have u : (a.point-z.point + s*(a.flag-z.flag)) / t ≤
      ((a.point+s*a.flag)-K.sum-((n:ℝ)-K.length)*t) / t := by
    exact div_le_div_of_nonneg_right (by linarith only [v]) p.threshold.le
  rw [sub_div, mul_div_cancel_right₀ _ p.threshold.ne'] at u
  rw [add_div] at u
  linarith only [u]

theorem necessary (a : Budget) (test : (K.length : ℝ) ≤ M.dim a) :
    K.sum ≤ a.weigh s := by
  have d : 0 ≤ (a.weigh s - K.sum)/t := by linarith only [p.cut a, test]
  have q := (le_div_iff₀ p.threshold).mp d
  rw [zero_mul] at q
  exact sub_nonneg.mp q

theorem read_cost (G : Set Budget) (grid : p.chosen ∈ G) :
    IsLeast {v | ∃ z ∈ G, (K.length : ℝ) ≤ M.dim z ∧ z.weigh s = v} K.sum := by
  refine ⟨⟨p.chosen,grid,M.obtain_rank p.chosen p.good,p.exact_cost⟩,?_⟩
  rintro _ ⟨z,_,ok,rfl⟩
  exact p.necessary z ok

end Prefix
end Menu
end FlagRecovery.Probe
