import ReturnPlane.Waiting
import ReturnPlane.Clock
import ReturnPlane.RankOne
import ReturnPlane.Renewal

/-! # Returning at an arbitrary marked word -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

variable {A : Type*}

abbrev Other (v : List A) := {w : List A // w.length = v.length ∧ w ≠ v}

namespace Other

variable (v : List A)

instance [Finite A] : Finite (Other v) := by
  have h : Set.Finite (Set.range (List.ofFn : (Fin v.length → A) → List A)) :=
    Set.finite_range _
  apply (h.subset (t := {w : List A | w.length = v.length ∧ w ≠ v}) ?_).to_subtype
  rintro w ⟨l,_⟩
  have a : w ∈ Set.range (List.ofFn : (Fin w.length → A) → List A) :=
    ⟨w.get,List.ofFn_get w⟩
  rw [← l]
  exact a

def read : Option (Other v) → List A
  | none => v
  | some w => w.val

theorem size (i : Option (Other v)) : (read v i).length = v.length := by
  cases i with
  | none => rfl
  | some w => exact w.property.1

theorem distinct : Function.Injective (read v) := by
  rintro (_|a) (_|b) h
  · rfl
  · exact (b.property.2 h.symm).elim
  · exact (a.property.2 h).elim
  · exact congrArg some (Subtype.ext h)

theorem exists_read (w : List A) (hw : w.length = v.length) : ∃ i, read v i = w := by
  by_cases h : w = v
  · exact ⟨none,h.symm⟩
  · exact ⟨some ⟨w,hw,h⟩,rfl⟩

variable [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Measure A) [IsProbabilityMeasure p] (pos : ∀ i, p {i} ≠ 0)

include pos in
theorem draw_positive (w : List A) : 0 < draw p w.length {w} := by
  rw [draw_atom]
  induction w with
  | nil => exact one_pos
  | cons i w ih => exact ENNReal.mul_pos (pos i) ih.ne'

def law : Measure (Option (Other v)) :=
  (draw p v.length).map (Function.invFun (read v))

instance law_prob : IsProbabilityMeasure (law v p) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

omit [IsProbabilityMeasure p] in
theorem preserving : MeasurePreserving (read v) (law v p) (draw p v.length) := by
  refine ⟨measurable_of_countable _,?_⟩
  rw [law,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  refine (Measure.map_congr ?_).trans (Measure.map_id)
  filter_upwards [size_draw p v.length] with w hw
  exact Function.invFun_eq (exists_read v w hw)

omit [IsProbabilityMeasure p] in
theorem atom (i : Option (Other v)) : law v p {i} = draw p v.length {read v i} := by
  conv_rhs => rw [← (preserving v p).map_eq,Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  congr 1
  ext j
  exact (distinct v).eq_iff.symm

include pos in
theorem atom_pos (i : Option (Other v)) : 0 < law v p {i} := by
  rw [atom]
  simpa only [size] using draw_positive p pos (read v i)

/-- The block distribution is fixed by the original letter law and the marked word. -/
def model (pos : ∀ i, p {i} ≠ 0) : Blocks (Other v) where
  t := law v p {none}
  p i := law v p {some i}
  mark := atom_pos v p pos _
  pos _ := atom_pos v p pos _
  total := by
    have a := lintegral_countable' (μ := law v p) (fun _ => 1)
    simpa only [lintegral_const,measure_univ,one_mul,cases_sum] using a.symm

theorem model_raw (pos : ∀ i, p {i} ≠ 0) : (model v p pos).raw = law v p := by
  apply Measure.ext_of_singleton
  intro i
  rw [Blocks.raw_atom]
  cases i <;> rfl

theorem block (pos : ∀ i, p {i} ≠ 0) :
    MeasurePreserving (read v) (model v p pos).raw (draw p v.length) := by
  rw [model_raw]
  exact preserving v p

theorem chance (pos : ∀ i, p {i} ≠ 0) :
    (model v p pos).chance = (weight (fun i => p {i}) v).toReal := by
  change (law v p {none}).toReal = _
  rw [atom,read,draw_atom]

end Other

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

namespace AffineReturn

variable {A X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : A → X →ᵃ[ℝ] X} {q : ℝ≥0} {x y : X}

def rest (f : A → X →ᵃ[ℝ] X) (v : List A) := fun i : Other v => word f i.val

theorem compiled (f : A → X →ᵃ[ℝ] X) (v : List A) :
    maps (letters (word f v) (rest f v)) = fun i => branch (maps f) (Other.read v i) := by
  funext i z
  cases i with
  | none => exact word_eq f v z
  | some w => exact word_eq f w.val z

theorem all_live (nocut : ∀ u, ∃ z t, word f u z ≠ word f u t)
    (v : List A) (ws : List (Option (Other v))) :
    ∃ z t, word (letters (word f v) (rest f v)) ws z ≠
      word (letters (word f v) (rest f v)) ws t := by
  obtain ⟨z,t,a⟩ := nocut (ws.flatMap (Other.read v))
  refine ⟨z,t,?_⟩
  rw [word_eq,word_eq,compiled,substituted]
  rwa [word_eq,word_eq] at a

theorem word_lip (hq : q < 1) (lf : ∀ i, LipschitzWith q (f i))
    {u : List A} (len : 0 < u.length) : LipschitzWith q (word f u) := by
  rw [show ⇑(word f u) = branch (maps f) u from funext (word_eq f u)]
  cases u with
  | nil => simp at len
  | cons i u =>
    have s := branch_lip (f := maps f) (fun j => (lf j).weaken hq.le) u
    simpa only [mul_one] using (lf i).comp s

def expense (f : A → X →ᵃ[ℝ] X) (v : List A) (x y : X) :=
  loss (word f v) (rest f v) x y

variable [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Measure A) [IsProbabilityMeasure p] (pos : ∀ i, p {i} ≠ 0)
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- A single positive rank-one word suffices. The entropy counts the
products of the original affine maps at every integer time. The inverse
mean return time, in letters, is the probability of v divided by its length. -/
theorem minimal_one (v : List A) (len : 0 < v.length)
    (rank : Module.finrank ℝ (word f v).linear.range = 1)
    (nocut : ∀ u, ∃ z t, word f u z ≠ word f u t)
    (hq : q < 1) (lf : ∀ i, LipschitzWith q (f i))
    (sep : word f v x ≠ word f v y) (full : affineSpan ℝ μ.support = ⊤)
    (stat : μ = Measure.sum fun i => p {i} • μ.map (f i)) :
    ∃ h : ℝ, Tendsto (fun n : ℕ => positionEntropy p (maps f) n / n) atTop (𝓝 h) ∧
      (Integrable (expense f v x y) (Other.model v p pos).law →
        Ball.Hausdorff μ (min 1 (h / ((draw p v.length).real {v} / v.length *
          ∫ w, expense f v x y w ∂(Other.model v p pos).law)))) ∧
      (¬ Integrable (expense f v x y) (Other.model v p pos).law → Ball.Hausdorff μ 0) := by
  let d := Other.model v p pos
  have a := Other.block v p pos
  have eq : μ = Measure.sum fun i => d.raw {i} •
      μ.map (maps (letters (word f v) (rest f v)) i) := by
    rw [compiled]
    exact iterate_stationary (f := maps f) a (fun i => (lf i).continuous.measurable) stat
  have lr (i : Other v) : LipschitzWith q (rest f v i) :=
    word_lip hq lf (i.property.1.symm ▸ len)
  have claim := rank_one d rank (all_live nocut v) hq (word_lip hq lf len) lr sep full eq
  obtain ⟨h,r⟩ := entropy_limit p (maps f)
  refine ⟨h,r,fun he => ?_,claim.2⟩
  obtain ⟨H,s,D⟩ := claim.1 he
  rw [compiled] at s
  have val := tendsto_nhds_unique s (rescale a (maps f) len r)
  have chance : d.chance = (draw p v.length).real {v} := by
    rw [Measure.real,draw_atom]
    exact Other.chance v p pos
  rw [val,chance] at D
  rw [show ∀ a b : ℝ, h / (a / v.length * b) = h * v.length / (a * b) from by
    intro a b
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring]
  exact D

end AffineReturn

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open Density

variable {I X : Type*}
    [MeasurableSpace I] [Countable I]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {ρ : Measure I} [IsProbabilityMeasure ρ] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A finite-entropy description of a point in any separable metric space. -/
theorem atomic {C : I → X} (live : ∀ i, ρ {i} ≠ 0)
    (info : Integrable (fun i => bits (ρ.real {i})) ρ)
    (code : MeasurePreserving C ρ μ) :
    Integrable (fun x => bits (μ.real {x})) μ ∧ Ball.Hausdorff μ 0 := by
  have weight (i) : 0 < ρ.real {i} ∧ ρ.real {i} ≤ μ.real {C i} := by
    refine ⟨ENNReal.toReal_pos (live _) (measure_ne_top _ _),?_⟩
    rw [Measure.real,Measure.real,← code.map_eq,Measure.map_apply code.measurable
      (measurableSet_singleton _)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.singleton_subset_iff.mpr rfl))
  constructor
  · let F := fun x => bits (μ.real {x})
    have m : Measurable F := by
      intro s ms
      have e : F ⁻¹' s = (Set.range C ∩ F ⁻¹' s) ∪
          ((Set.range C)ᶜ ∩ (fun _ : X => (0:ℝ)) ⁻¹' s) := by
        ext x
        by_cases h : x ∈ Set.range C
        · simp [h]
        have ep : C ⁻¹' {x} = ∅ := Set.eq_empty_of_forall_notMem fun i hi => h ⟨i,hi⟩
        have z : F x = 0 := by
          simp [F,bits,Measure.real,← code.map_eq,Measure.map_apply code.measurable
            (measurableSet_singleton _),ep]
        simp [h,z]
      rw [e]
      exact ((Set.countable_range C).mono inter_subset_left).measurableSet.union
        ((Set.countable_range C).measurableSet.compl.inter (measurable_const ms))
    apply (code.integrable_comp m.aestronglyMeasurable).mp
    apply Integrable.mono_nonneg info (m.comp code.measurable).aestronglyMeasurable
    · exact ae_of_all _ fun i => div_nonneg
        (neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one)) log_two_pos.le
    exact ae_of_all _ fun i => Report.bits_le (weight i).1 (weight i).2
  apply complete
  have model : Exponent (fun _ => 1) 0 := by simp [Exponent]
  have hs : ∀ᵐ i ∂ρ, C i ∈ μ.support := by
    apply ae_of_ae_map code.measurable.aemeasurable (p := fun x => x ∈ μ.support)
    rw [code.map_eq]
    exact Measure.support_mem_ae
  have e : ∀ᵐ x ∂ρ.map C, Ball.Dyadic μ 0 x := by
    apply (ae_map_iff code.measurable.aemeasurable (Ball.measurable_dyadic μ 0)).mpr
    filter_upwards [hs] with i hi
    apply dyadic_of_exponent hi
    refine between ((weight i).1.trans_le (weight i).2) model model (fun _ _ => one_pos) ?_
    intro r hr
    rw [mul_one]
    exact ⟨measureReal_mono (Set.singleton_subset_iff.mpr (mem_ball_self hr)),measureReal_le_one⟩
  rwa [code.map_eq] at e

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

variable {A X : Type*}

namespace Blocks

variable [Finite A] (d : Blocks A)

theorem absorbing_rate (f : A → X → X) (z : X) :
    Tendsto (fun n : ℕ => positionEntropy d.raw
      (alphabet f (fun _ => ()) (fun _ => z)) n / n) atTop (𝓝 0) := by
  have bij (u) : Function.Bijective (run f (fun _ => ()) (fun _ => z) u) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨(),Subsingleton.elim _ _⟩⟩
  have r : Tendsto (fun j : ℕ => positionEntropy d.law
      (run f (fun _ => ()) (fun _ => z)) j / j) atTop (𝓝 0) := by
    have eq : ∀ i k : List (List A), branch (run f (fun _ => ()) (fun _ => z)) i =
        branch (run f (fun _ => ()) (fun _ => z)) k := fun _ _ => Subsingleton.elim _ _
    have un (u : List (List A)) :
        {v | branch (run f (fun _ => ()) (fun _ => z)) v =
          branch (run f (fun _ => ()) (fun _ => z)) u} = Set.univ :=
      Set.eq_univ_of_forall fun v => eq v u
    simp [positionEntropy,un]
  simpa only [mul_zero] using d.rate_nats bij r

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : A → X → X} {z : X}

theorem absorbing_code (mf : ∀ i, Measurable (f i))
    (eq : μ = Measure.sum fun i => d.raw {i} •
      μ.map (alphabet f (fun _ => ()) (fun _ => z) i)) :
    MeasurePreserving (fun u => branch f u z) d.law μ := by
  have stat : μ = d.t • μ.map (fun _ => z) +
      Measure.sum fun i => d.p i • μ.map (f i) := by
    apply eq.trans
    ext s hs
    rw [Measure.sum_apply _ hs,cases_sum,Measure.add_apply,Measure.sum_apply _ hs]
    simp only [raw_atom,prob,alphabet]
    rfl
  have mix := expand d mf measurable_const stat
  have mc : Measurable (fun u => branch f u z) := measurable_of_countable _
  refine ⟨mc,?_⟩
  rw [law,Measure.map_sum mc.aemeasurable]
  refine Eq.trans ?_ mix.symm
  congr 1
  funext u
  rw [Measure.map_smul,Measure.map_dirac' mc]
  change d.mass u • Measure.dirac (branch f u z) = d.mass u • μ.map (fun _ => branch f u z)
  simp [Measure.map_const]

end Blocks

/-- A constant word suffices on any separable metric space.
No contraction or moment hypothesis is needed. -/
theorem minimal_zero [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (p : Measure A) [IsProbabilityMeasure p] (pos : ∀ i, p {i} ≠ 0)
    {μ : Measure X} [IsProbabilityMeasure μ] {f : A → X → X}
    (mf : ∀ i, Measurable (f i))
    (stat : μ = Measure.sum fun i => p {i} • μ.map (f i))
    (v : List A) (len : 0 < v.length) (z : X) (absorbs : ∀ x, branch f v x = z) :
    Tendsto (fun n : ℕ => positionEntropy p f n / n) atTop (𝓝 0) ∧
      Integrable (fun x => bits (μ.real {x})) μ ∧ Ball.Hausdorff μ 0 := by
  let d := Other.model v p pos
  let g := fun i : Other v => branch f i.val
  have a := Other.block v p pos
  have id : (fun i => branch f (Other.read v i)) =
      alphabet g (fun _ => ()) (fun _ => z) := by
    funext i x
    cases i with
    | none => exact absorbs x
    | some _ => rfl
  have st := iterate_stationary a mf stat
  have gg (i) : branch f (Other.read v i) = alphabet g (fun _ => ()) (fun _ => z) i := congrFun id i
  simp_rw [gg] at st
  have b := d.absorbing_code (f := g) (fun i => branch_meas mf _) st
  refine ⟨?_,atomic (fun i => by rw [Blocks.law_atom]; exact (d.mass_pos i).ne') d.entropy b⟩
  obtain ⟨h,r⟩ := entropy_limit p f
  have s := rescale a f len r
  rw [id] at s
  have val := tendsto_nhds_unique s (d.absorbing_rate g z)
  rwa [← (mul_eq_zero.mp val).resolve_right (by positivity)]

end CutOverlaps.History.Junction.ReturnPlane
end
