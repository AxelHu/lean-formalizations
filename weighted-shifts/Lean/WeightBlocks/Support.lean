module
public import WeightBlocks.Frostman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Convex.Combination

/-!
# A supporting price from the actual finite family
We use the weighted product to obtain a maximizer and a scalar logarithmic
inequality to avoid any boundary differentiability assumption.
-/
@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset Real Filter Topology
open scoped Classical

variable {F : Type*} [Fintype F] {p b u : F → ℝ} {V : Set (F → ℝ)}

def value (p b : F → ℝ) := ∏ z, (b z) ^ (p z)

def scoreLog (p b : F → ℝ) := ∑ z, p z * log (b z)

theorem value_pos (p : F → ℝ) (hb : ∀ z, 0 < b z) : 0 < value p b :=
  prod_pos fun z _ => rpow_pos_of_pos (hb z) _

theorem value_log (p : F → ℝ) (hb : ∀ z, 0 < b z) :
    log (value p b) = scoreLog p b := by
  unfold value scoreLog
  rw [Real.log_prod (fun x _ => (rpow_pos_of_pos (hb x) _).ne')]
  exact sum_congr rfl fun x _ => log_rpow (hb x) _

theorem maximize (hp : ∀ z, 0 < p z) (hv : V.Finite)
    (hr : V ⊆ Set.Icc (0:F→ℝ) 1)
    (hh : ∃ u ∈ convexHull ℝ V, ∀ z, 0 < u z) :
    ∃ b ∈ convexHull ℝ V, (∀ z, 0 < b z ∧ b z ≤ 1) ∧
      ∀ u ∈ convexHull ℝ V, (∀ z, 0 < u z) → scoreLog p u ≤ scoreLog p b := by
  obtain ⟨w,hw,h₀⟩ := hh
  have hc : Continuous (value p) :=
    continuous_finsetProd univ fun x _ =>
      (continuous_apply x).rpow_const fun _ => Or.inr (hp x).le
  obtain ⟨b,hb,hm⟩ :=
    (hv.isCompact_convexHull ℝ).exists_isMaxOn ⟨w,hw⟩ hc.continuousOn
  have hbound := convexHull_min hr (convex_Icc (𝕜:=ℝ) _ _) hb
  have hpos := (value_pos p h₀).trans_le (hm hw)
  have hb₀ (x : F) : 0 < b x := by
    apply lt_of_le_of_ne (show 0 ≤ b x from hbound.1 x)
    intro hz
    have he : value p b = 0 := Finset.prod_eq_zero (mem_univ x) (by
      rw [← hz, Real.zero_rpow (hp x).ne'])
    exact hpos.ne' he
  refine ⟨b,hb,fun z => ⟨hb₀ z,hbound.2 z⟩,fun u hu hh' => ?_⟩
  rw [← value_log p hh', ← value_log p hb₀]
  exact log_le_log (value_pos p hh') (hm hu)

theorem log_tangent (hp : ∀ z, 0 < p z) (h₁ : ∑ z, p z = 1)
    (hb : ∀ z, 0 < b z) (hu : ∀ z, 0 < u z)
    (h : scoreLog p u ≤ scoreLog p b) :
    1 ≤ ∑ z, p z * (b z/u z) := by
  have ht (z : F) : p z * (log (b z) - log (u z)) ≤ p z * (b z/u z-1) := by
    rw [← log_div (hb z).ne' (hu z).ne']
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hb z) (hu z))) (hp z).le
  have hs := sum_le_sum (s:=univ) fun z _ => ht z
  simp only [mul_sub,sum_sub_distrib,mul_one,h₁] at hs
  unfold scoreLog at h
  linarith only [hs,h]

theorem price_plane (hp : ∀ z, 0 < p z) (h₁ : ∑ z, p z = 1)
    (hb : ∀ z, 0 < b z) (hu : ∀ z, 0 ≤ u z)
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      scoreLog p ((1-t) • b + t • u) ≤ scoreLog p b) :
    ∑ z, p z * (u z / b z) ≤ 1 := by
  let v := fun (t : ℝ) (z : F) => (1-t)*b z+t*u z
  have hz (z : F) : v 0 z = b z := by simp [v]
  have hh (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : ∀ z, 0 < v t z := fun z =>
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (hb z)) (mul_nonneg ht.1.le (hu z))
  let f (t : ℝ) := ∑ z, p z * ((u z-b z)/v t z)
  have hf : ContinuousAt f 0 := by
    unfold ContinuousAt f
    refine tendsto_finsetSum _ fun z _ => ?_
    change ContinuousAt (fun t => p z*((u z-b z)/v t z)) 0
    refine continuousAt_const.mul (continuousAt_const.div ?_ ?_)
    · unfold v
      fun_prop
    · exact (show v 0 z ≠ 0 by rw [hz]; exact (hb z).ne')
  have hm (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : f t ≤ 0 := by
    have hl := log_tangent hp h₁ hb (hh t ht) (h t ht)
    have he : t * f t = 1 - ∑ z, p z * (b z/v t z) := by
      unfold f
      rw [mul_sum, ← h₁, ← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      have hne := (hh t ht z).ne'
      field_simp
      unfold v
      ring
    exact nonpos_of_mul_nonpos_right (by linarith only [he,hl]) ht.1
  have ht : f 0 ≤ 0 := le_of_tendsto (hf.continuousWithinAt (s:=Set.Ioi 0))
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hm)
  simp only [f, hz, sub_div, div_self (hb _).ne', mul_sub, mul_one, sum_sub_distrib, h₁] at ht
  exact sub_nonpos.mp ht

end
end WeightBlocks.Pool
