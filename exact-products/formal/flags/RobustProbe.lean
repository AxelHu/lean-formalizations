import ProbeMenu

/-!
Inverse rank reading from approximate scalar values. Only the
selected slope needs to be on a lattice. No comparison on a
different price ray is required.
-/

noncomputable section
namespace FlagRecovery.Probe
open Greedy

theorem integer_gap {v x y t δ : ℝ} (hv : 0 < v)
    (scale : v*t*δ ≤ 1)
    (hx : ∃ i : ℤ, v*x = (i:ℝ)) (hy : ∃ j : ℤ, v*y = (j:ℝ)) (lt : x < y) :
    x + t*δ ≤ y := by
  obtain ⟨i,dx⟩ := hx
  obtain ⟨j,dy⟩ := hy
  have ij := mul_lt_mul_of_pos_left lt hv
  rw [dx,dy] at ij
  have a : i < j := by exact_mod_cast ij
  have b : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  apply le_of_mul_le_mul_left _ hv
  rw [mul_add,dx,dy,← mul_assoc]
  exact (add_le_add_right scale _).trans b

namespace Menu

/-- A grid in scaled units. For slope u/v and whole costs this takes
step = v, and any δ such that v*t*δ ≤ 1 is admissible. -/
structure Tests (M : Menu) (G : Set Budget) (s δ : ℝ) where
  step : ℝ
  step_pos : 0 < step
  positive : 0 < δ
  grid : ∀ z ∈ G, ∃ i : ℤ, step*z.weigh s = (i:ℝ)
  actual : Budget → ℝ
  sample : Budget → ℝ
  design : ∀ z ∈ G, |actual z - M.dim z| ≤ δ/4
  observe : ∀ z ∈ G, |sample z - actual z| ≤ δ/8

namespace Tests
variable {M : Menu} {s δ : ℝ} {G : Set Budget} (T : M.Tests G s δ)

def positive_test (z : Budget) (k : ℕ) := (k:ℝ)-δ/2 ≤ T.sample z

def bills (k : ℕ) := {v | ∃ z ∈ G, T.positive_test z k ∧ z.weigh s = v}

theorem hit {z : Budget} (mem : z ∈ G) {k : ℕ} (yes : (k:ℝ) ≤ M.dim z) :
    T.positive_test z k := by
  unfold positive_test
  linarith only [(abs_le.mp (T.design z mem)).1,(abs_le.mp (T.observe z mem)).1,
    T.positive,yes]

theorem within {z : Budget} (mem : z ∈ G) {k : ℕ} (read : T.positive_test z k) :
    (k:ℝ)-δ < M.dim z := by
  unfold positive_test at read
  linarith only [(abs_le.mp (T.design z mem)).2,(abs_le.mp (T.observe z mem)).2,
    T.positive,read]

theorem cap (small : δ ≤ 1) {k : ℕ} (visible : (T.bills k).Nonempty) :
    k ≤ M.limit := by
  obtain ⟨_,z,mem,pass,_⟩ := visible
  by_contra! bad
  have h : (M.limit:ℝ)+1 ≤ k := by exact_mod_cast bad
  linarith only [T.within mem pass, M.below z (M.rank_offer z), h, small]

variable {K L : List ℝ} {t : ℝ} (p : M.Prefix s t K L)

theorem shortfall (mem : p.chosen ∈ G) (scale : T.step*t*δ ≤ 1)
    {z : Budget} (hz : z ∈ G) (low : z.weigh s < K.sum) :
    M.dim z ≤ (K.length:ℝ)-δ := by
  have h := T.grid _ mem
  rw [p.exact_cost] at h
  have gap := integer_gap T.step_pos scale (T.grid _ hz) h low
  apply (p.cut z).trans
  have q : (z.weigh s - K.sum)/t ≤ -δ := by
    rw [div_le_iff₀ p.threshold]
    linarith only [gap]
  linarith only [q]

theorem robust (mem : p.chosen ∈ G) (scale : T.step*t*δ ≤ 1) :
    IsLeast (T.bills K.length) K.sum := by
  refine ⟨⟨p.chosen,mem,T.hit mem (M.obtain_rank _ p.good),p.exact_cost⟩,?_⟩
  rintro _ ⟨z,hz,pass,rfl⟩
  exact le_of_not_gt fun lt => (T.within hz pass).not_ge (T.shortfall p mem scale hz lt)

/-- The rank-increase costs are successive differences of two
independently measured minima. Multiplicities are retained. -/
theorem recover {u w : ℝ} {tail : List ℝ}
    (P : M.Prefix s t K (w::tail)) (Q : M.Prefix s u (K ++ [w]) tail)
    (pin : P.chosen ∈ G) (qin : Q.chosen ∈ G)
    (ps : T.step*t*δ ≤ 1) (qs : T.step*u*δ ≤ 1) :
    sInf (T.bills (K.length+1)) - sInf (T.bills K.length) = w := by
  have a := (T.robust P pin ps).csInf_eq
  have b := (T.robust Q qin qs).csInf_eq
  simp only [List.length_append,List.length_singleton,List.sum_append,List.sum_singleton] at b
  rw [b,a]
  ring

end Tests
end Menu
end FlagRecovery.Probe
