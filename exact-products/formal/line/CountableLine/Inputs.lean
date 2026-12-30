import CountableLine.Compatibility
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Report
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : Law A} {S : Similarities A E}
variable [Countable A]

omit [Nonempty A] in
/-- Only the names of letters need a finite mean spelling.
Their maps and ratios need not factor over those digits. -/
lemma binary_names (p : Law A) (pos : ∀ i, p.μ {x | x 0 = i} ≠ 0)
    (ent : FiniteCost p.μ (letter A)) :
    ∃ f : A → List (Fin 2), Function.Injective f ∧ (∀ i, 0 < (f i).length) ∧
      Integrable (fun x ↦ ((f (x 0)).length : ℝ)) p.μ := by
  let P := mass p.μ (letter A)
  have totalP : HasSum P 1 := total p.μ (letter A)
  have hP (i : A) : 0 < P i := ENNReal.toReal_pos (pos i) (measure_ne_top _ _)
  let d := fun i ↦ ⌈bits (P i)⌉₊ + 1
  have low (n : ℕ) (i : A) (e : d i = n) : ((2:ℝ)^n)⁻¹ ≤ P i := by
    apply (Real.log_le_log_iff (by positivity) (hP i)).mp
    rw [Real.log_inv, Real.log_pow, neg_le]
    apply (div_le_iff₀ log_two_pos).mp
    change bits (P i) ≤ (n:ℝ)
    rw [← e]
    exact (Nat.le_ceil _).trans (by unfold d; push_cast; linarith)
  have bound (n : ℕ) : Nonempty ({i : A // d i = n} ↪ (Fin n → Fin 2)) := by
    let s := {i : A | d i = n}
    have small : ∀ᶠ i in cofinite, P i < ((2:ℝ)^n)⁻¹ :=
      totalP.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (by positivity))
    have hs : s.Finite := by
      refine (show {i | ¬ P i < ((2:ℝ)^n)⁻¹}.Finite from small).subset ?_
      intro i hi
      exact (low n i hi).not_gt
    letI := hs.fintype
    change Nonempty (s ↪ (Fin n → Fin 2))
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    let S := hs.toFinset
    have le : ∑ i ∈ S, P i ≤ 1 :=
      (totalP.summable.sum_le_tsum S (fun i _ ↦ (hP i).le)).trans_eq totalP.tsum_eq
    have k := (Finset.sum_le_sum (s := S)
      (fun i hi ↦ low n i (hs.mem_toFinset.mp hi))).trans le
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      one_mul] at k
    have card : S.card = Fintype.card s := Set.Finite.card_toFinset hs
    rw [card] at k
    exact_mod_cast k
  let T (n : ℕ) (i : {x : A // d x = n}) := List.ofFn ((bound n).some i)
  have len (n : ℕ) (i : {x : A // d x = n}) : (T n i).length = n := List.length_ofFn
  have inj {n m : ℕ} {i : {x : A // d x = n}} {j : {x : A // d x = m}}
      (e : T n i = T m j) : i.val = j.val := by
    have same := congrArg List.length e
    rw [len, len] at same
    subst m
    exact congrArg Subtype.val ((bound n).some.injective (List.ofFn_injective e))
  let f := fun i ↦ T (d i) ⟨i,rfl⟩
  have length (i : A) : (f i).length = d i := len _ _
  refine ⟨f, fun i j h ↦ inj h, fun i ↦ by rw [length]; exact Nat.succ_pos _, ?_⟩
  have m := ((letter A).measurable (fun i ↦ ((f i).length : ℝ))).aestronglyMeasurable
    (μ := p.μ)
  apply (Integrable.add (show Integrable (info p.μ (letter A)) p.μ from ent)
    (integrable_const (2:ℝ))).mono' m
  refine ae_of_all _ fun x ↦ ?_
  change ‖((f (x 0)).length : ℝ)‖ ≤ bits (P (x 0)) + 2
  rw [length,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  unfold d
  push_cast
  linarith [Nat.ceil_lt_add_one (bits_nn p.μ (letter A) (x 0))]

namespace UniformMaps

variable (g : SimInput A E)

/-- A common upper bound on ratios and a common ball for translations. -/
def Uniform : Prop :=
  ∃ q B : ℝ, 0 < q ∧ q < 1 ∧ 0 < B ∧ (∀ i, g.r i ≤ q) ∧ (∀ i, ‖g.b i‖ ≤ B)

variable {g} (u : Uniform g)
include u

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] [Nonempty A]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma contraction :
    ∃ q R : ℝ, 0 < q ∧ q < 1 ∧ 0 < R ∧ (∀ i, g.r i ≤ q) ∧
      ∀ w : List A, ‖points g.f w 0‖ ≤ R := by
  obtain ⟨q,B,hq,hq',hB,b,h⟩ := u
  have p := sub_pos.mpr hq'
  let R := B / (1 - q)
  have r : 0 < R := div_pos hB p
  refine ⟨q,R,hq,hq',r,b,?_⟩
  intro w
  induction w with
  | nil => change ‖(0 : E)‖ ≤ R; simpa using r.le
  | cons i w ih =>
    change ‖g.f i (points g.f w 0)‖ ≤ R
    rw [g.act]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (g.pos i).le,(g.U i).norm_map]
    apply (add_le_add (h i) (mul_le_mul (b i) ih (norm_nonneg _) hq.le)).trans
    have e : R * (1 - q) = B := div_mul_cancel₀ _ p.ne'
    nlinarith only [e]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] [Nonempty A]
    [MeasurableSpace E] [BorelSpace E] in
section
theorem limit_zero (x : Path A) :
    Tendsto (fun n => points g.f (chunk n x) 0) atTop (𝓝 (g.Y x)) := by
  obtain ⟨q,R,hq,l,r,b,h⟩ := contraction u
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le l).mul_const R
  rw [zero_mul] at t
  have c : CauchySeq (fun n => points g.f (chunk n x) 0) := by
    refine Metric.cauchySeq_iff'.mpr fun ε e => ?_
    obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds e)).exists
    refine ⟨n,fun k hk => ?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    have a : points g.f (chunk (n+m) x) 0 =
        points g.f (chunk n x) (points g.f (chunk m (shift n x)) 0) := by
      rw [chunk_add,points,move_append]
      rfl
    rw [a,g.word_dist,dist_zero_right]
    have d := g.factor_bound hq b (chunk n x)
    rw [length_chunk] at d
    exact (mul_le_mul d (h _) (norm_nonneg _) (pow_nonneg hq.le _)).trans_lt hn
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete c
  rwa [SimInput.Y,hy.limUnder_eq]

theorem limit (x : Path A) (z : E) :
    Tendsto (fun n => points g.f (chunk n x) z) atTop (𝓝 (g.Y x)) := by
  obtain ⟨q,R,hq,l,_,b,_⟩ := contraction u
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le l).mul_const (dist z 0)
  rw [zero_mul] at t
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [(Metric.tendsto_nhds.mp (limit_zero u x)) (ε/2) (half_pos e),
    t.eventually (gt_mem_nhds (half_pos e))] with n hn h
  refine (dist_triangle _ (points g.f (chunk n x) 0) _).trans_lt ?_
  rw [g.word_dist]
  have a := g.factor_bound hq b (chunk n x)
  rw [length_chunk] at a
  exact (add_lt_add ((mul_le_mul_of_nonneg_right a dist_nonneg).trans_lt h) hn).trans_eq
    (add_halves _)

theorem coded : Coded g.f g.Y := by
  intro x
  have a := (limit_zero u x).comp (tendsto_add_atTop_nat 1)
  have c : Continuous (g.f (x 0)) := by
    simp_rw [show (g.f (x 0) : E → E) = (fun y => g.b (x 0) + g.r (x 0) • g.U (x 0) y)
      from funext (g.act _)]
    exact continuous_const.add ((g.U _).continuous.const_smul _)
  apply tendsto_nhds_unique a
  apply (c.continuousAt.tendsto.comp (limit_zero u (shift 1 x))).congr'
  filter_upwards with n
  rw [Function.comp_apply,Function.comp_apply,WordInfo.first]
  rfl

theorem bounded : ∃ R : ℝ, 0 < R ∧ ∀ x, ‖g.Y x‖ ≤ R := by
  obtain ⟨q,R,_,_,r,_,h⟩ := contraction u
  exact ⟨R,r,fun x => le_of_tendsto (limit_zero u x).norm (Eventually.of_forall fun _ => h _)⟩

end

omit [Nonempty A] in
theorem measurable : Measurable g.Y :=
  measurable_of_tendsto_metrizable (f := fun n x => points g.f (chunk n x) 0)
    (fun n => (reading A n).measurable (fun w => points g.f w 0))
    (tendsto_pi_nhds.mpr (limit_zero u))

def system (u : Uniform g) : Similarities A E where
  f := g.f
  ρ := g.r
  Y := g.Y
  pos := g.pos
  small := g.small
  similarity := g.similarity
  code := coded u
  causal := g.causal
  measurable := measurable u

omit [Nonempty A] in
theorem data (p : Law A) (trivial : CommonStates.Readout.Trivial p.pair)
    (pos : ∀ i, p.μ {x | x 0 = i} ≠ 0) (ent : FiniteCost p.μ (letter A))
    (loss : HasFiniteIntegral (fun x ↦ -Real.log (g.r (x 0))) p.μ) :
    IntegrableWords p (system u) := by
  obtain ⟨f,hf,long,avg⟩ := binary_names p pos ent
  have v := u
  obtain ⟨q,B,a,b,_,h,_⟩ := v
  exact ⟨trivial, pos, bounded u, 2, by decide, ⟨f,hf,long,avg,loss,q,a,b,h⟩⟩

/-- From the actual contractions and letter entropy to exact dimension.
There is no coding or auxiliary spelling among the hypotheses. -/
theorem dimension (p : Law A) (trivial : CommonStates.Readout.Trivial p.pair)
    (pos : ∀ i, p.μ {x | x 0 = i} ≠ 0) (ent : FiniteCost p.μ (letter A))
    (loss : HasFiniteIntegral (fun x ↦ -Real.log (g.r (x 0))) p.μ)
    (dim : Module.finrank ℝ E = 1) :
    Tendsto (fun n : ℕ => (system u).entropy p ⊥ n / n) atTop
      (𝓝 ((system u).speed p ⊥)) ∧
    Ball.Hausdorff (p.μ.map g.Y) (min 1 ((system u).speed p ⊥ / Trip.chi p g.r)) ∧
    (system u).hn p - (system u).hV p ⊥ =
      min (Trip.chi p g.r) ((system u).speed p ⊥) :=
  (data u p trivial pos ent loss).line dim

end UniformMaps

end CutOverlaps.History.Junction
end
