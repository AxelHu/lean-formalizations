import RenewalReports

/-! An alphabet with one distinguished symbol. Each return word
consists of the letters before the next distinguished symbol. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

variable {A Z : Type*}

private def listSplit (A : Type*) : Unit ⊕ (A × List A) ≃ List A where
  toFun
    | .inl _ => []
    | .inr (i,w) => i :: w
  invFun
    | [] => .inl ()
    | i :: w => .inr (i,w)
  left_inv x := by cases x <;> rfl
  right_inv w := by cases w <;> rfl

theorem lists (f : List A → ℝ≥0∞) :
    ∑' w, f w = f [] + ∑' i, ∑' w, f (i :: w) := by
  rw [← (listSplit A).tsum_eq f, ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.tsum_prod']
  simp [listSplit]

def weight (p : A → ℝ≥0∞) : List A → ℝ≥0∞
  | [] => 1
  | i :: w => p i * weight p w

def scan (g : A → Z → Z) : List A → Z → Z
  | [] => id
  | i :: w => scan g w ∘ g i

/-- Unroll a defective probability recursion without assuming that
the series of its path weights has finite mass. -/
theorem unroll (g : A → Z → Z) {p : A → ℝ≥0∞} {r v : Z → ℝ≥0∞}
    (defect : ∑' i, p i < 1) (bound : ∀ z, v z ≤ 1)
    (step : ∀ z, v z = r z + ∑' i, p i * v (g i z)) (z : Z) :
    v z = ∑' w : List A, weight p w * r (scan g w z) := by
  let a := fun (n : ℕ) (x : Z) (w : List A) =>
    if w.length < n then weight p w * r (scan g w x) else 0
  have trunc (n : ℕ) (x : Z) :
      (∑' w, a (n+1) x w) = r x + ∑' i, p i * ∑' w, a n (g i x) w := by
    rw [lists]
    congr 1
    · simp [a,weight,scan]
    apply tsum_congr
    intro i
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro w
    simp [a,weight,scan,mul_assoc]
  let q := ∑' i, p i
  have bounds (n : ℕ) (x : Z) :
      (∑' w, a n x w) ≤ v x ∧ v x ≤ (∑' w, a n x w) + q ^ n := by
    induction n generalizing x with
    | zero => simpa [a] using bound x
    | succ n ih =>
      rw [trunc,step x]
      constructor
      · exact add_le_add le_rfl (ENNReal.tsum_le_tsum fun i =>
          mul_le_mul_of_nonneg_left (ih (g i x)).1 (zero_le _))
      rw [add_assoc,pow_succ',show q = ∑' i, p i from rfl,← ENNReal.tsum_mul_right,
        ← ENNReal.tsum_add]
      apply add_le_add le_rfl
      apply ENNReal.tsum_le_tsum
      intro i
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (ih (g i x)).2 (zero_le _)
  apply le_antisymm
  · have lim := tendsto_const_nhds (x := ∑' w, weight p w * r (scan g w z)) |>.add
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one defect)
    rw [add_zero] at lim
    apply ge_of_tendsto lim
    filter_upwards with n
    exact (bounds n z).2.trans (add_le_add (ENNReal.tsum_le_tsum fun w => by
      simp [a]; split <;> simp) le_rfl)
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let n := s.sup List.length + 1
  have eq : (∑ w ∈ s, weight p w * r (scan g w z)) = ∑ w ∈ s, a n z w := by
    apply Finset.sum_congr rfl
    intro w hw
    have h : w.length < n := Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hw)
    simp [a,h]
  rw [eq]
  exact (ENNReal.sum_le_tsum s).trans (bounds n z).1

end Renewal
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

variable {A X Y : Type*}

/-- The marked letter has probability t. The remaining probabilities
are unnormalised. In particular an empty intervening word is allowed. -/
structure Blocks (A : Type*) where
  t : ℝ≥0∞
  p : A → ℝ≥0∞
  mark : 0 < t
  pos : ∀ i, 0 < p i
  total : t + ∑' i, p i = 1

namespace Blocks

variable (d : Blocks A)

theorem short : ∑' i, d.p i < 1 := by
  by_contra! h
  have bad := (add_le_add (le_refl d.t) h).trans_eq d.total
  exact (ENNReal.lt_add_right (by simp : (1:ℝ≥0∞) ≠ ∞) d.mark.ne').not_ge
    (by rwa [add_comm])

def mass (w : List A) : ℝ≥0∞ := weight d.p w * d.t

theorem mass_pos (w : List A) : 0 < d.mass w := by
  apply ENNReal.mul_pos _ d.mark.ne'
  apply ne_of_gt
  induction w with
  | nil => exact one_pos
  | cons i w ih => exact ENNReal.mul_pos (d.pos i).ne' ih.ne'

theorem total_mass : ∑' w, d.mass w = 1 := by
  exact (unroll (fun _ : A => id) (Z := Unit) (r := fun _ => d.t) (v := fun _ => 1)
    d.short (fun _ => le_rfl) (fun _ => by simpa using d.total.symm) ()).symm

theorem mass_fin (w : List A) : d.mass w ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum (f := d.mass) w).trans_eq d.total_mass)

theorem t_fin : d.t ≠ ∞ := by simpa [mass,weight] using d.mass_fin []

theorem p_fin (i : A) : d.p i ≠ ∞ :=
  ((ENNReal.le_tsum (f := d.p) i).trans_lt d.short).ne_top

variable [MeasurableSpace (List A)]

def law : Measure (List A) := Measure.sum fun w => d.mass w • Measure.dirac w

instance law_probability : IsProbabilityMeasure d.law where
  measure_univ := by
    rw [law,Measure.sum_apply _ MeasurableSet.univ]
    simpa [Measure.smul_apply] using d.total_mass

theorem law_atom [MeasurableSingletonClass (List A)] (w : List A) :
    d.law {w} = d.mass w := by
  rw [law,Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single w]
  · simp [Measure.smul_apply]
  intro j hj
  simp [Measure.smul_apply,hj]

end Blocks

def branch (f : A → X → X) : List A → X → X
  | [] => id
  | i :: w => f i ∘ branch f w

end Renewal
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

variable {A : Type*}

namespace Blocks

variable (d : Blocks A)

theorem mass_cons (i : A) (w : List A) : d.mass (i :: w) = d.p i * d.mass w := by
  simp only [mass,weight,mul_assoc]

end Blocks

end Renewal
end
