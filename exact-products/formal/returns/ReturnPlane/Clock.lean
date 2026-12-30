import ReturnPlane.Names
import CutOverlaps.JunctionLocalization
import ReturnPlane.Waiting
import ReturnPlane.Renewal
import Mathlib.Analysis.Subadditive

/-! # An entropy comparison at every pair of times -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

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

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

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

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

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

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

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

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts UniformMaps

variable {A X E : Type*}

/-- Entropy in nats of the product, summing over all spellings of
the same map. The input measure is the one-letter distribution. -/
def positionEntropy [MeasurableSpace A] (p : Measure A) (f : A → X → X) (n : ℕ) :=
  ∫ u, -Real.log ((draw p n).real {v | branch f v = branch f u}) ∂draw p n

theorem in_bits [MeasurableSpace A] (p : Measure A) (f : A → X → X) (n : ℕ) :
    positionBits p f n = positionEntropy p f n / Real.log 2 := by
  rw [positionBits,positionEntropy,← integral_div]
  rfl

namespace Blocks
variable [Finite A] (d : Blocks A)
    {f : A → X → X} {c : E → X} {b : X → E}

theorem rate_nats (bij : ∀ u, Function.Bijective (run f b c u)) {a : ℝ}
    (r : Tendsto (fun j : ℕ => positionEntropy d.law (run f b c) j / j) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => positionEntropy d.raw (alphabet f b c) n / n)
      atTop (𝓝 (d.chance*a)) := by
  have e := d.rate f b c bij (a := a / Real.log 2) (by
    refine (r.div_const (Real.log 2)).congr' ?_
    filter_upwards with n
    rw [in_bits,div_right_comm])
  have z := e.mul_const (Real.log 2)
  rw [mul_right_comm,div_mul_cancel₀ _ log_two_pos.ne',mul_comm] at z
  refine z.congr' ?_
  filter_upwards with n
  rw [in_bits,div_right_comm,div_mul_cancel₀ _ log_two_pos.ne']

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem spelling (g : SimInput (List A) E)
    (act : ∀ w y, g.f w y = b (branch f w (c y))) (n : ℕ) :
    positionEntropy d.law (run f b c) n = mapEntropy (productSource d.law) g n := by
  have e : run f b c = (fun w => ⇑(g.f w)) := funext fun w => (funext (act w)).symm
  have z (v u : List (List A)) :
      branch (run f b c) v = branch (run f b c) u ↔ points g.f v = points g.f u := by
    rw [e]
    constructor
    · intro h
      apply Equiv.ext
      intro x
      rw [← branch_eq,← branch_eq,h]
    intro h
    funext x
    rw [branch_eq,branch_eq,h]
  let F := fun u => -Real.log ((draw d.law n).real {v | branch (run f b c) v = branch (run f b c) u})
  have mp : MeasurePreserving (chunk n) (Line.independent d.law) (draw d.law n) :=
    ⟨meas_chunk n,rfl⟩
  change (∫ u, F u ∂draw d.law n) = _
  rw [← copy_integral mp F]
  unfold mapEntropy
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [F,Measure.real]
  rw [draw,Measure.map_apply (meas_chunk _) (Set.to_countable _).measurableSet]
  have same : chunk n ⁻¹' {v | branch (run f b c) v = branch (run f b c) (chunk n x)} =
      {y | points g.f (chunk n y) = points g.f (chunk n x)} := Set.ext fun _ => z _ _
  rw [same]
  rfl

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- A stationary measure admitting a rank-one return. Both h and
the mean logarithmic loss in the denominator are per original block. -/
theorem original
    (lf : ∀ i, LipschitzWith 1 (f i)) (lc : LipschitzWith 1 c) (lb : LipschitzWith 1 b)
    (stat : μ = d.t • μ.map (c ∘ b) + Measure.sum fun i => d.p i • μ.map (f i))
    (g : SimInput (List A) E) (u : Uniform g)
    (act : ∀ w y, g.f w y = b (branch f w (c y)))
    (loss : Integrable (fun w => -Real.log (g.r w)) d.law)
    (dim : Module.finrank ℝ E = 1) (mov : ¬ ∃ z, ∀ i, g.f i z = z) :
    ∃ h : ℝ, Tendsto (fun n : ℕ => positionEntropy d.raw (alphabet f b c) n / n)
        atTop (𝓝 h) ∧
      Ball.Hausdorff μ (min 1 (h / (d.chance * ∫ w, -Real.log (g.r w) ∂d.law))) := by
  obtain ⟨h,r,dimh⟩ := renewal d lf lc lb stat g u act loss dim mov
  have bij (w : List A) : Function.Bijective (run f b c w) := by
    rw [show run f b c w = ⇑(g.f w) from (funext (act w)).symm]
    exact (g.f w).bijective
  refine ⟨d.chance * h,d.rate_nats bij ?_,?_⟩
  · simp_rw [d.spelling g act]
    exact r
  rw [mul_div_mul_left _ _ d.chance_pos.ne']
  exact dimh

end Blocks

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Line

variable {A I X : Type*}
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {p : Measure A} [IsProbabilityMeasure p]
    {q : Measure I} [IsProbabilityMeasure q] {m : ℕ} {g : I → List A}
    (block : MeasurePreserving g q (draw p m))

include block in
omit [IsProbabilityMeasure q] in
theorem iterate_stationary [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : A → X → X} (mf : ∀ i, Measurable (f i))
    (eq : μ = Measure.sum fun i => p {i} • μ.map (f i)) :
    μ = Measure.sum fun i => q {i} • μ.map (branch f (g i)) := by
  let F := Function.uncurry (branch f)
  have a : Measurable F := measurable_from_prod_countable_right (branch_meas mf)
  have h : MeasurePreserving (chunk m) (independent p) (draw p m) := ⟨meas_chunk m,rfl⟩
  have b := h.prod (MeasurePreserving.id μ)
  have w : MeasurePreserving F ((draw p m).prod μ) μ := by
    refine ⟨a,?_⟩
    rw [← b.map_eq,Measure.map_map a b.measurable]
    exact (walk_preserving mf (stationary mf eq) m).map_eq
  have c := w.comp (block.prod (MeasurePreserving.id μ))
  ext s hs
  conv_lhs => rw [← c.map_eq,Measure.map_apply c.measurable hs,
    Measure.prod_apply (c.measurable hs),lintegral_countable']
  rw [Measure.sum_apply _ hs]
  apply tsum_congr
  intro i
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (branch_meas mf _) hs,mul_comm]
  rfl

include block in
theorem reletter (f : A → X → X) (k : ℕ) :
    positionEntropy q (fun i => branch f (g i)) k = positionEntropy p f (k*m) := by
  have a := blocked_draw p block k
  rw [positionEntropy,positionEntropy,← copy_integral a
    (fun u => -Real.log ((draw p (k*m)).real {v | branch f v = branch f u}))]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  have same : {v | branch (fun i => branch f (g i)) v = branch (fun i => branch f (g i)) w} =
      List.flatMap g ⁻¹' {u | branch f u = branch f (w.flatMap g)} :=
    Set.ext fun v => by simp only [Set.mem_setOf_eq,Set.mem_preimage,substituted]
  simp only [Measure.real,same]
  rw [← Measure.map_apply a.measurable (Set.to_countable _).measurableSet,a.map_eq]

include block in
theorem rescale (f : A → X → X) (hm : 0 < m) {h : ℝ}
    (r : Tendsto (fun n : ℕ => positionEntropy p f n / n) atTop (𝓝 h)) :
    Tendsto (fun k : ℕ => positionEntropy q (fun i => branch f (g i)) k / k)
      atTop (𝓝 (h*m)) := by
  have grow : Tendsto (fun k : ℕ => k*m) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hm) tendsto_id
  refine ((r.comp grow).mul_const (m:ℝ)).congr' ?_
  filter_upwards with k
  change positionEntropy p f (k*m) / ((k*m:ℕ):ℝ) * m = _
  rw [reletter block,Nat.cast_mul,show positionEntropy p f (k*m) / ((k:ℝ)*m) =
    positionEntropy p f (k*m) / k / m from by ring,div_mul_cancel₀ _ (by positivity)]

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open Report
variable {A X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (p : Measure A) [IsProbabilityMeasure p] (f : A → X → X)

private lemma finite_positions {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Countable Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {g : Ω → List A}
    (e : MeasurePreserving g μ (draw p n)) :
    FiniteCost μ (report f g) := by
  haveI : Nonempty A := by
    by_contra! hempty
    have h := measure_univ (μ := p)
    rw [show (Set.univ : Set A) = ∅ from Set.ext fun a => isEmptyElim a,measure_empty] at h
    exact zero_ne_one h
  let W := Report.point e.measurable
  have size : ∀ᵐ z ∂μ, (g z).length = n := by
    apply ae_of_ae_map e.measurable.aemeasurable (p := fun w => w.length = n)
    rw [e.map_eq]
    exact size_draw p n
  have iw : Integrable (fun z => ((W z).length : ℝ)) μ :=
    (integrable_const (n : ℝ)).congr (size.mono fun _ h => congrArg Nat.cast h.symm)
  exact (Report.finer (Y := report f g) (price W iw).1
    (ae_of_all _ fun _ => ae_of_all _ fun _ h =>
      (report_eq _ _ _ _).mpr (congrArg _ h))).1

theorem positions_subadditive : Subadditive (positionBits p f) := by
  intro m n
  let μ := (draw p m).prod (draw p n)
  have a : MeasurePreserving Prod.fst μ (draw p m) := measurePreserving_fst
  have b : MeasurePreserving Prod.snd μ (draw p n) := measurePreserving_snd
  have c := split_draw p m n
  rw [← observed f p _ c,← observed f p _ a,← observed f p _ b]
  have ab := Report.combined (finite_positions p f a) (finite_positions p f b)
  refine le_trans ?_ ab.2
  refine (Report.finer ab.1 ?_).2
  refine ae_of_all _ fun x => ae_of_all _ fun y h => ?_
  have l := (report_eq _ _ _ _).mp (Prod.mk.inj h).1
  have r := (report_eq _ _ _ _).mp (Prod.mk.inj h).2
  apply (report_eq _ _ _ _).mpr
  funext z
  simp only [Function.uncurry,branch_append,l,r]

theorem entropy_limit :
    ∃ h : ℝ, Tendsto (fun n : ℕ => positionEntropy p f n / n) atTop (𝓝 h) := by
  have h := positions_subadditive p f
  have b : BddBelow (Set.range fun n : ℕ => positionBits p f n / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg _)
    rw [← observed f p n (MeasurePreserving.id (draw p n))]
    exact integral_nonneg (fun _ => bits_nn _ _ _)
  refine ⟨h.lim * Real.log 2,((h.tendsto_lim b).mul_const _).congr' ?_⟩
  filter_upwards with n
  rw [in_bits,div_right_comm,div_mul_cancel₀ _ log_two_pos.ne']

end CutOverlaps.History.Junction.ReturnPlane
end
