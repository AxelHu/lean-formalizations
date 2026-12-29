import RenewalClock

/-! Entropy rates of actual map products and the change of clock. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

open Report

variable {Ω A X Y : Type*}

abbrev Positions (f : A → X → X) := Set.range (branch f)

instance [Countable A] (f : A → X → X) : Countable (Positions f) :=
  Set.countable_range _

/-- The entropy of the actual maps, in bits. No quotient of the
ambient space is taken in this definition. -/
def positionBits [MeasurableSpace A] (p : Measure A) (f : A → X → X) (n : ℕ) :=
  ∫ u, bits ((draw p n).real {v | branch f v = branch f u}) ∂draw p n

section
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]

def report (f : A → X → X) (g : Ω → List A) : Report Ω (Positions f) :=
  ⟨fun x => ⟨branch f (g x),g x,rfl⟩,fun _ => (Set.to_countable _).measurableSet⟩

lemma report_eq (f : A → X → X) (g : Ω → List A) (x y : Ω) :
    report f g x = report f g y ↔ branch f (g x) = branch f (g y) :=
  Subtype.ext_iff

theorem observed [MeasurableSpace A] [Countable A] {μ : Measure Ω} {g : Ω → List A}
    (f : A → X → X) (p : Measure A) (n : ℕ) (e : MeasurePreserving g μ (draw p n)) :
    H μ (report f g) = positionBits p f n := by
  rw [positionBits,← copy_integral e (fun u => bits ((draw p n).real {v | branch f v = branch f u}))]
  unfold H
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have a : (report f g).fibre (report f g x) = g ⁻¹' {v | branch f v = branch f (g x)} :=
    Set.ext fun y => report_eq f g y x
  simp only [info,mass,a,Measure.real]
  rw [← Measure.map_apply e.measurable
    (Set.to_countable _).measurableSet,e.map_eq]

end

namespace Blocks

variable [Finite A] (d : Blocks A)

theorem clock (f : A → X → X) (b : X → Y) (c : Y → X)
    (bij : ∀ u, Function.Bijective (run f b c u)) (n j : ℕ) :
    |positionBits d.raw (alphabet f b c) n - positionBits d.law (run f b c) j| ≤
      3 + unitCost (Option A) * d.radius n j := by
  let M := draw d.law (n+j)
  let F := fixedWord (A := A) n
  let P := report (alphabet f b c) F
  let Q := report (run f b c) (List.take j)
  let T := Report.point (measurable_of_countable (note (A := A) n j))
  let W := Report.point (measurable_of_countable F)
  have raw : MeasurePreserving F M (draw d.raw n) := d.raw_preserving n _ (by omega)
  have part : MeasurePreserving (List.take j) M (draw d.law j) := draw_take _ _ _ (by omega)
  have size : ∀ᵐ z ∂M, (F z).length = n :=
    (size_draw d.law (n+j)).mono fun _ h => fixed_size (by omega)
  have iw : Integrable (fun z => ((W z).length : ℝ)) M :=
    (integrable_const (n : ℝ)).congr (size.mono fun _ e => congrArg Nat.cast e.symm)
  have cp : FiniteCost M P :=
    (Report.finer (Y := P) (price W iw).1 (ae_of_all _ fun x => ae_of_all _ fun y h =>
      (report_eq _ _ _ _).mpr (congrArg _ h))).1
  have side_cost := d.burden n j
  have ct := triple_price T side_cost.1
  have via : ∀ᵐ x ∂M, ∀ᵐ y ∂M, T y = T x → (P y = P x ↔ Q y = Q x) := by
    filter_upwards [size] with x hx
    filter_upwards [size] with y hy
    intro h
    unfold P Q
    rw [report_eq,report_eq]
    exact decode bij (fit n j y) (fit n j x) (hy.trans hx.symm) h
  have cq : FiniteCost M Q :=
    (Report.finer (Y := Q) (Report.combined cp ct.1).1 (via.mono fun x ex => ex.mono
      fun y ey h => (ey (Prod.mk.inj h).2).mp (Prod.mk.inj h).1)).1
  rw [← observed _ _ _ raw,← observed _ _ _ part]
  exact (convert_both cp cq ct.1 via).trans (ct.2.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left side_cost.2 (unitCost_pos _).le)))

end Blocks

end Renewal
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

variable {A X Y : Type*}
namespace Blocks
variable (d : Blocks A)

theorem scaled_radius {u : ℕ → ℕ}
    (lim : Tendsto (fun n => (u n : ℝ) / n) atTop (𝓝 d.chance)) :
    Tendsto (fun n => d.radius n (u n) / n) atTop (𝓝 0) := by
  have boot := (lim.mul (tendsto_const_div_atTop_nhds_zero_nat d.miss)).sqrt
  have gap := (lim.sub_const d.chance).abs
  have res := ((boot.add gap).add
    (tendsto_const_div_atTop_nhds_zero_nat (3*d.miss))).div_const d.chance
  simp only [mul_zero,Real.sqrt_zero,sub_self,abs_zero,add_zero,zero_div] at res
  refine res.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n:ℝ) := by positivity
  have eq : (↑(u n) / (n:ℝ)) * (d.miss / n) = ↑(u n)*d.miss / (n:ℝ)^2 := by ring
  rw [eq,Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) d.miss_nn),Real.sqrt_sq p.le,
    show ↑(u n) / (n:ℝ) - d.chance = (↑(u n) - d.chance*n)/n from by field_simp,
    abs_div,abs_of_pos p,radius]
  ring

theorem carry {f g : ℕ → ℝ} {a C : ℝ}
    (b : ∀ n j, |f n - g j| ≤ 3 + C * d.radius n j)
    (rate : Tendsto (fun j => g j / j) atTop (𝓝 a)) :
    Tendsto (fun n => f n / n) atTop (𝓝 (a*d.chance)) := by
  let u := fun n : ℕ => ⌊d.chance * n⌋₊
  have grow : Tendsto u atTop atTop := tendsto_nat_floor_mul_atTop _ d.chance_pos
  have h : Tendsto (fun n => (u n : ℝ) / n) atTop (𝓝 d.chance) :=
    (tendsto_nat_floor_mul_div_atTop d.chance_pos.le).comp tendsto_natCast_atTop_atTop
  have r : Tendsto (fun n => g (u n) / n) atTop (𝓝 (a*d.chance)) := by
    refine ((rate.comp grow).mul h).congr' ?_
    filter_upwards [grow.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply]
    rw [←mul_div_assoc,div_mul_cancel₀ _ (by positivity : (u n:ℝ) ≠ 0)]
  have small := (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)).add
    ((d.scaled_radius h).const_mul C)
  rw [mul_zero,add_zero] at small
  have l := r.sub small
  have v := r.add small
  rw [sub_zero] at l
  rw [add_zero] at v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l v
  · intro n
    have z := div_le_div_of_nonneg_right (abs_sub_le_iff.mp (b n (u n))).2
      (Nat.cast_nonneg (α := ℝ) n)
    rw [sub_div,add_div,mul_div_assoc] at z
    linarith only [z]
  intro n
  have z := div_le_div_of_nonneg_right (abs_sub_le_iff.mp (b n (u n))).1
    (Nat.cast_nonneg (α := ℝ) n)
  rw [sub_div,add_div,mul_div_assoc] at z
  linarith only [z]

theorem rate [Finite A] (f : A → X → X) (b : X → Y) (c : Y → X)
    (bij : ∀ u, Function.Bijective (run f b c u)) {a : ℝ}
    (r : Tendsto (fun j : ℕ => positionBits d.law (run f b c) j / j) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => positionBits d.raw (alphabet f b c) n / n)
      atTop (𝓝 (a*d.chance)) :=
  d.carry (d.clock f b c bij) r

end Blocks

end Renewal
end
