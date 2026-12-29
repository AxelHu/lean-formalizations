import RenewalMoments

/-! Control of the information needed to compare the two clocks. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

variable {A X : Type*}

theorem size_integral [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (μ : Measure X) (k : X → ℕ) (h : (∫⁻ x, (k x : ℝ≥0∞) ∂μ) ≠ ∞) :
    Integrable (fun x => (k x : ℝ)) μ ∧
    (∫ x, (k x : ℝ) ∂μ) = (∫⁻ x, (k x : ℝ≥0∞) ∂μ).toReal := by
  have m := (measurable_of_countable (fun x => (k x : ℝ))).aestronglyMeasurable (μ := μ)
  have a : 0 ≤ᵐ[μ] (fun x => (k x : ℝ)) := ae_of_all _ fun x => Nat.cast_nonneg _
  refine ⟨⟨m,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_ofReal a]
    simpa only [ENNReal.ofReal_natCast] using lt_top_iff_ne_top.mpr h
  rw [integral_eq_lintegral_of_nonneg_ae a m]
  simp

/-- A form of the mean deviation bound which does not divide until
the last step. -/
theorem deviation [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {p q j : ℝ} (hq : 0 ≤ q) (hj : 0 ≤ j)
    (S : X → ℝ) (i : Integrable S μ) (s : Integrable (fun x => S x ^ 2) μ)
    (mean : p * (∫ x, S x ∂μ) = j) (sq : p^2 * (∫ x, S x ^ 2 ∂μ) = j * (j+q))
    (n : ℝ) : p * (∫ x, |S x - n| ∂μ) ≤ Real.sqrt (j*q) + |j - p*n| := by
  let a := ∫ x, |S x - n| ∂μ
  have cost : Integrable (fun x => |S x - n|) μ := (i.sub (integrable_const n)).abs
  have low : 2*a*a ≤ (∫ x, S x ^ 2 ∂μ) - 2*n * (∫ x, S x ∂μ) + (n^2+a^2) := by
    have le : ∀ x, 2*a * |S x - n| ≤ S x ^ 2 - 2*n * S x + (n^2 + a^2) := by
      intro x
      nlinarith only [sq_nonneg (|S x - n| - a),sq_abs (S x - n)]
    have h := integral_mono (cost.const_mul (2*a))
      ((s.sub (i.const_mul (2*n))).add (integrable_const (n^2+a^2))) le
    simp only [Pi.add_apply,Pi.sub_apply] at h
    have isub : Integrable (fun x => S x ^ 2 - 2*n*S x) μ := s.sub (i.const_mul _)
    rw [integral_const_mul,integral_add isub (integrable_const _),
      integral_sub s (i.const_mul _),integral_const_mul,integral_const,
      probReal_univ,one_smul] at h
    exact h
  have h : (p*a)^2 ≤ j*q + (j-p*n)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left low (sq_nonneg p),sq,
      congrArg (fun u => p*n*u) mean]
  apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  refine h.trans ?_
  rw [add_sq,Real.sq_sqrt (mul_nonneg hj hq),sq_abs]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

def ticks (z : List (List A)) := ((emit z).length : ℝ)

namespace Blocks

variable (d : Blocks A)

def chance := d.t.toReal
def miss := d.q.toReal

theorem chance_pos : 0 < d.chance := ENNReal.toReal_pos d.mark.ne' d.t_fin
theorem miss_nn : 0 ≤ d.miss := ENNReal.toReal_nonneg

theorem chance_add : d.chance + d.miss = 1 := by
  rw [chance,miss,← ENNReal.toReal_add d.t_fin d.q_fin,unit_split,ENNReal.toReal_one]

variable [Countable A]

theorem duration_real (j : ℕ) : Integrable ticks (draw d.law j) ∧
    d.chance * (∫ z, ticks z ∂draw d.law j) = j := by
  have a := size_integral (draw d.law j) (fun z => (emit z).length) (d.mean_finite j)
  refine ⟨a.1,?_⟩
  unfold ticks
  rw [a.2,chance,← ENNReal.toReal_mul]
  exact (congrArg ENNReal.toReal (d.first_moment j)).trans (ENNReal.toReal_natCast _)

theorem square_real (j : ℕ) : Integrable (fun z => (ticks z)^2) (draw d.law j) ∧
    d.chance^2 * (∫ z, (ticks z)^2 ∂draw d.law j) = j * (j+d.miss) := by
  have e : (∫⁻ z, (((emit z).length ^ 2 : ℕ) : ℝ≥0∞) ∂draw d.law j) =
      d.mean j (fun n => (n : ℝ≥0∞)^2) := by simp [mean]
  have a := size_integral (draw d.law j) (fun z => (emit z).length ^ 2)
    (e.symm ▸ d.square_finite j)
  rw [e] at a
  simp only [Nat.cast_pow] at a
  unfold ticks
  refine ⟨a.1,?_⟩
  rw [a.2,chance,← ENNReal.toReal_pow,← ENNReal.toReal_mul,d.square_moment,
    ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) d.q_fin,ENNReal.toReal_natCast,miss]

theorem fluctuation (j n : ℕ) :
    d.chance * (∫ z, |ticks z - n| ∂draw d.law j) ≤
    Real.sqrt (j*d.miss) + |j - d.chance*n| :=
  deviation d.miss_nn (Nat.cast_nonneg j) ticks (d.duration_real j).1 (d.square_real j).1
    (d.duration_real j).2 (d.square_real j).2 n

theorem short_edge (n : ℕ) (f : List (Option A) → ℕ)
    (b : d.t * (∫⁻ v, (f v : ℝ≥0∞) ∂draw d.raw n) ≤ d.q) :
    Integrable (fun v => (f v : ℝ)) (draw d.raw n) ∧
    d.chance * (∫ v, (f v : ℝ) ∂draw d.raw n) ≤ d.miss := by
  have fin := ne_top_of_le_ne_top d.q_fin b
  have a := size_integral (draw d.raw n) f (fun e => fin (by rw [e,ENNReal.mul_top d.mark.ne']))
  refine ⟨a.1,?_⟩
  rw [a.2,chance,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono d.q_fin b

end Blocks

end Renewal
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

open Report
variable {Ω A I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def unitCost (A : Type*) := 1 + Real.log (Nat.card A) / Real.log 2

section
variable (A) [Finite A] [Nonempty A]

lemma card_pos : 0 < (Nat.card A : ℝ) := by exact_mod_cast Nat.card_pos

lemma unitCost_pos : 0 < unitCost A := by
  have c : (1:ℝ) ≤ Nat.card A := by exact_mod_cast Nat.card_pos (α := A)
  exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (Real.log_nonneg c) log_two_pos.le)

/-- Reference probability on all finite strings. -/
def uniform : Blocks A where
  t := ENNReal.ofReal (1 / 2)
  p := fun _ => ENNReal.ofReal (1 / (2 * Nat.card A))
  mark := by positivity
  pos := fun _ => by have := card_pos A; positivity
  total := by
    letI := Fintype.ofFinite A
    have h := card_pos A
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
      nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (1:ℝ) / 2 + Nat.card A * (1/(2 * Nat.card A)) = 1 from by
        field_simp
        ring,ENNReal.ofReal_one]

lemma one_cost (i : A) : bits ((uniform A).p i).toReal = unitCost A := by
  have h := card_pos A
  change bits (ENNReal.ofReal (1/(2 * Nat.card A))).toReal = _
  rw [unitCost,bits,ENNReal.toReal_ofReal (by positivity),Real.log_div (by norm_num)
    (by positivity),Real.log_one,Real.log_mul (by norm_num) (by positivity)]
  field_simp [log_two_pos.ne']
  ring

theorem length_price (w : List A) :
    bits ((uniform A).mass w).toReal = 1 + unitCost A * w.length := by
  induction w with
  | nil =>
    rw [Blocks.mass,weight,one_mul, List.length_nil,Nat.cast_zero,mul_zero,add_zero]
    change bits (ENNReal.ofReal (1/2)).toReal = 1
    rw [bits,ENNReal.toReal_ofReal (by norm_num),one_div,Real.log_inv,neg_neg,
      div_self log_two_pos.ne']
  | cons i w ih =>
    let d := uniform A
    rw [Blocks.mass_cons,ENNReal.toReal_mul,Report.bits_mul
      (ENNReal.toReal_pos (d.pos i).ne' (d.p_fin i))
      (ENNReal.toReal_pos (d.mass_pos w).ne' (d.mass_fin w)), one_cost,ih,
      List.length_cons,Nat.cast_succ]
    ring

end

theorem price [Finite A] [Nonempty A] (s : Report Ω (List A))
    (cost : Integrable (fun x => ((s x).length : ℝ)) μ) :
    FiniteCost μ s ∧ H μ s ≤ 1 + unitCost A * (∫ x, ((s x).length : ℝ) ∂μ) := by
  let d := uniform A
  have t : HasSum (fun w => (d.mass w).toReal) 1 := by
    have a := ENNReal.hasSum_toReal (show ∑' w, d.mass w ≠ ∞ by rw [d.total_mass]; simp)
    rwa [← ENNReal.tsum_toReal_eq d.mass_fin,d.total_mass,ENNReal.toReal_one] at a
  have i : Integrable (fun x => 1 + unitCost A * ((s x).length : ℝ)) μ :=
    (integrable_const 1).add (cost.const_mul _)
  have b := Report.predict (μ := μ) (X := s) (fun _ => ENNReal.toReal_nonneg) t i
    (ae_of_all _ fun x => ⟨ENNReal.toReal_pos (d.mass_pos _).ne' (d.mass_fin _),length_price A _⟩)
  rwa [integral_add (integrable_const _) (cost.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at b

theorem convert_both [Countable A] [Countable I] [Countable J]
    {P : Report Ω I} {Q : Report Ω J} {T : Report Ω A}
    (cp : FiniteCost μ P) (cq : FiniteCost μ Q) (ct : FiniteCost μ T)
    (via : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, T y = T x → (P y = P x ↔ Q y = Q x)) :
    |H μ P - H μ Q| ≤ H μ T := by
  have a := Report.combined cp ct
  have b := Report.combined cq ct
  have one := Report.finer (Y := Q) a.1 (via.mono fun x ex => ex.mono fun y ey hy =>
    (ey (Prod.mk.inj hy).2).mp (Prod.mk.inj hy).1)
  have two := Report.finer (Y := P) b.1 (via.mono fun x ex => ex.mono fun y ey hy =>
    (ey (Prod.mk.inj hy).2).mpr (Prod.mk.inj hy).1)
  exact abs_sub_le_iff.mpr ⟨by linarith only [two.2,b.2],by linarith only [one.2,a.2]⟩

def load (s : Side A) : ℝ :=
  s.1.length + ((s.2.1.length : ℝ) + s.2.2.length)

theorem triple_price [Finite A] (T : Report Ω (Side A))
    (i : Integrable (fun x => load (T x)) μ) :
    FiniteCost μ T ∧ H μ T ≤ 3 + unitCost (Option A) * (∫ x, load (T x) ∂μ) := by
  let W := T.post Prod.fst
  let U := T.post (fun s => s.2.1)
  let V := T.post (fun s => s.2.2)
  have part (g : Side A → List (Option A)) (le : ∀ s, ((g s).length : ℝ) ≤ load s) :
      Integrable (fun x => (((T.post g) x).length : ℝ)) μ :=
    i.mono_nonneg (T.measurable (fun s => ((g s).length : ℝ))).aestronglyMeasurable
      (ae_of_all _ fun _ => Nat.cast_nonneg _) (ae_of_all _ fun x => le (T x))
  have a := part Prod.fst (fun s => by unfold load; exact le_add_of_nonneg_right (by positivity))
  have b := part (fun s => s.2.1) (fun s => by unfold load; linarith only [Nat.cast_nonneg (α := ℝ) s.1.length,Nat.cast_nonneg (α := ℝ) s.2.2.length])
  have c := part (fun s => s.2.2) (fun s => by unfold load; linarith only [Nat.cast_nonneg (α := ℝ) s.1.length,Nat.cast_nonneg (α := ℝ) s.2.1.length])
  have h1 := price W a
  have h2 := price U b
  have h3 := price V c
  have short := combined h2.1 h3.1
  have joint := combined h1.1 short.1
  have big : FiniteCost μ T ∧ H μ T ≤ H μ (W.pair (U.pair V)) :=
    finer joint.1 (ae_of_all _ fun _ => ae_of_all _ fun _ => fun eq => eq)
  have cost : (∫ x, load (T x) ∂μ) = (∫ x, ((W x).length : ℝ) ∂μ) +
      ((∫ x, ((U x).length : ℝ) ∂μ) + (∫ x, ((V x).length : ℝ) ∂μ)) := by
    rw [← integral_add b c,← integral_add a (show Integrable
      (fun x => ((U x).length : ℝ) + ((V x).length : ℝ)) μ from b.add c)]
    rfl
  refine ⟨big.1,?_⟩
  rw [cost]
  linarith only [big.2,joint.2,short.2,h1.2,h2.2,h3.2]

end Renewal
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

variable {A : Type*}

def fixedWord (n : ℕ) (z : List (List A)) := (emit z).take n

def note (n j : ℕ) (z : List (List A)) :=
  side (fixedWord n z) (emit (z.take j))

lemma fit (n j : ℕ) (z : List (List A)) :
    aligned (fixedWord n z) (emit (z.take j)) := by
  intro i h k
  rw [fixedWord,List.length_take] at h
  rw [fixedWord,List.take_take,min_eq_left (le_min_iff.mp h).1]
  have e : emit z = emit (z.take j) ++ emit (z.drop j) := by
    rw [← emit_append,List.take_append_drop]
  rw [e,List.take_append_of_le_length k]

lemma fixed_size {n : ℕ} {z : List (List A)} (h : n ≤ z.length) :
    (fixedWord n z).length = n := by
  rw [fixedWord,List.length_take,min_eq_left (h.trans (emit_length z))]

lemma difference_bound (n j : ℕ) {z : List (List A)} (h : n ≤ z.length) :
    load (note n j z) ≤ ((headRun (fixedWord n z)).length : ℝ) +
      (|ticks (z.take j) - n| + 2 * lag (fixedWord n z)) := by
  have a := length_side (fixedWord n z) (emit (z.take j))
  rw [fixed_size h] at a
  exact a

section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable Y]
    [MeasurableSingletonClass Y] {μ : Measure X} {ν : Measure Y}
    {g : X → Y}

theorem copy_integral (m : MeasurePreserving g μ ν) (a : Y → ℝ) :
    (∫ x, a (g x) ∂μ) = ∫ y, a y ∂ν := by
  rw [← integral_map_of_stronglyMeasurable m.measurable (measurable_of_countable a).stronglyMeasurable,
    m.map_eq]

end

namespace Blocks

variable (d : Blocks A) [Countable A]

def radius (d : Blocks A) (n j : ℕ) :=
  (Real.sqrt (j*d.miss) + |j - d.chance*n| + 3*d.miss) / d.chance

/-- Only n+j independent runs are used on the common sample space. -/
theorem burden (n j : ℕ) : Integrable (fun z => load (note n j z)) (draw d.law (n+j)) ∧
    (∫ z, load (note n j z) ∂draw d.law (n+j)) ≤ d.radius n j := by
  let M := draw d.law (n+j)
  let F := fixedWord (A := A) n
  let B := fun v : List (Option A) => ((headRun v).length : ℝ)
  let T := fun v : List (Option A) => (lag v : ℝ)
  let L := fun z : List (List A) => |ticks z - n|
  let V := fun z : List (List A) => L (z.take j)
  let G := fun z => B (F z) + (V z + 2 * T (F z))
  have raw : MeasurePreserving F M (draw d.raw n) := d.raw_preserving n _ (by omega)
  have part : MeasurePreserving (List.take j) M (draw d.law j) := draw_take _ _ _ (by omega)
  have a := d.short_edge n (fun v => (headRun v).length) (d.edge n)
  have t := d.short_edge n lag (d.trailing n)
  have ia : Integrable (fun z => B (F z)) M := raw.integrable_comp_of_integrable a.1
  have it : Integrable (fun z => T (F z)) M := raw.integrable_comp_of_integrable t.1
  have il : Integrable V M := part.integrable_comp_of_integrable
    (((d.duration_real j).1.sub (integrable_const (n:ℝ))).abs)
  have ig : Integrable G M := ia.add (il.add (it.const_mul 2))
  have bound : ∀ᵐ z ∂M, load (note n j z) ≤ G z := (size_draw d.law (n+j)).mono
    fun z hz => difference_bound n j (by omega)
  have ok : Integrable (fun z => load (note n j z)) M :=
    ig.mono_nonneg (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun _ => by unfold load; positivity) bound
  refine ⟨ok,(integral_mono_ae ok ig bound).trans ?_⟩
  unfold G
  rw [integral_add ia (show Integrable (fun z => V z + 2 * T (F z)) M from
      il.add (it.const_mul 2)),integral_add il (it.const_mul 2), integral_const_mul,
    copy_integral raw B,copy_integral raw T,show (∫ z, V z ∂M) = _ from copy_integral part L,
    radius,le_div_iff₀ d.chance_pos]
  unfold B T L
  linarith only [a.2,t.2,d.fluctuation j n]

end Blocks

end Renewal
end
