import MeasurableGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

namespace Layers
open Real
open scoped Classical

variable {α : Type} [MeasurableSpace α] {F : Set α} {μ : Measure α}
  {g : α → ℝ} {K C c b : ℝ} {n m : ℕ} {x : α}

def low (F : Set α) (g : α → ℝ) (K : ℝ) (n : ℕ) :=
  {x ∈ F | g x < exp (-(n*K))}

def shell (F : Set α) (g : α → ℝ) (K : ℝ) (n : ℕ) :=
  {x ∈ F | exp (-((n+1:ℝ)*K)) ≤ g x ∧ (n = 0 ∨ g x < exp (-(n*K)))}

theorem low_meas (hf : MeasurableSet F) (hg : Measurable g) :
    MeasurableSet (low F g K n) := hf.inter (measurableSet_lt hg measurable_const)

theorem shell_meas (hf : MeasurableSet F) (hg : Measurable g) :
    MeasurableSet (shell F g K n) := by
  by_cases hn : n = 0
  · simp only [shell,hn,true_or,and_true]
    exact hf.inter (measurableSet_le measurable_const hg)
  · simp only [shell,hn,false_or]
    exact hf.inter ((measurableSet_le measurable_const hg).inter
      (measurableSet_lt hg measurable_const))

omit [MeasurableSpace α] in
theorem ordered (hk : 0 < K) (hn : n < m) :
    Disjoint (shell F g K n) (shell F g K m) := by
  apply Set.disjoint_left.mpr
  intro y hy hy'
  have hlt := hy'.2.2.resolve_left (by omega)
  have hg' : (n:ℝ)+1 ≤ m := by exact_mod_cast hn
  have hle : exp (-((m:ℝ)*K)) ≤ exp (-(((n:ℝ)+1)*K)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hg' hk.le))
  exact (not_lt.mpr (hle.trans hy.2.1)) hlt

omit [MeasurableSpace α] in
theorem separate (hk : 0 < K) : Pairwise (fun i j => Disjoint (shell F g K i) (shell F g K j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact ordered hk h
  · exact (ordered hk h).symm

omit [MeasurableSpace α] in
theorem parts (hk : 0 < K) :
    (⋃ n, shell F g K n) = {x ∈ F | 0 < g x} := by
  ext y
  rw [mem_iUnion]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨h.1,(exp_pos _).trans_le h.2.1⟩
  rintro ⟨hy,hg⟩
  have ht : Tendsto (fun k : ℕ => ((k:ℝ)+1)*K) atTop atTop :=
    Tendsto.atTop_mul_const hk (tendsto_atTop_mono
      (f:=fun k : ℕ => (k:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have he : ∃ k : ℕ, exp (-(((k:ℝ)+1)*K)) ≤ g y :=
    ((tendsto_exp_neg_atTop_nhds_zero.comp ht).eventually_le_const hg).exists
  refine ⟨Nat.find he,hy,Nat.find_spec he,?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find he) with hn|hn
  · exact Or.inl hn
  apply Or.inr
  have hm := Nat.find_min he (show Nat.find he-1 < Nat.find he by omega)
  rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel,not_le] at hm
  exact hm

end Layers
end FlagRecovery.Density
