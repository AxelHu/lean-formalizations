import NearbyExact
import DirectGauge

/-! A common gauge using the finite one-letter criterion. The
inequality 0.61 < 1-p holds throughout the full permitted range. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff ENNReal NNReal
namespace Critical.Cantor.Near
open FlagRecovery.Barrier FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Address
open Walk Jets Projection Quad Fibre Tree Critical.Fine

variable {z : Params}

variable {p : ℝ}

abbrev testOp (z : Params) (i : Bool) := pull 1 ((system z) i)

theorem test_inj (k : Small z) (i : Bool) : Function.Injective (testOp z i) :=
  pull_injective _ (k.bijective i).2

theorem compare_product (z : Params) (w : Walk.Path) : prodOp (testOp z) w = pull 1 (Projection.product (system z) w) := by
  have eq : Projection.product (system z) w = Passage.cylinder (system z) w := by
    induction w with
    | nil => rfl
    | cons i u ih =>
      rw [Projection.product,ih]
      simp only [Passage.cylinder,List.map_cons,List.prod_cons]
      rfl
  rw [eq]
  clear eq
  induction w using List.reverseRecOn with
  | nil => simp [Passage.cylinder,pull_one,prodOp]
  | append_singleton w i ih => rw [cylinder_snoc,pull_mul,← ih,snoc]

theorem test_upper (z : Params) (w : Walk.Path) : ‖prodOp (testOp z) w‖ ≤ ‖Projection.product (system z) w‖ := by
  rw [compare_product]
  simpa only [pow_one] using pull_norm_bound 1
    (norm_nonneg (Projection.product (system z) w)) (Projection.product (system z) w).le_opNorm

theorem rate_nonpos (k : Small z) (hp : Range p) (critical : CriticalEntropy (system z) p hp.1 hp.lt) :
    fractionalRate (coinTable hp) (system z) 0 1 ≤ 0 := by
  haveI := form_finite (E := Point) 1
  haveI := form_nontrivial (E := Point) (r := 1) (by simp [Point])
  obtain ⟨x,hx,hc⟩ := ((logarithm_window (bias hp) (bias_pos hp) (test_inj k)).and critical).exists
  have cmp : Passage.exponent (coinTable hp) (testOp z) ≤ -ent p := by
    apply le_of_tendsto_of_tendsto hx.limit hc
    filter_upwards with n
    have pos := norm_pos_iff.mpr (inj_nonzero (prod_inj (test_inj k) (part x n)))
    exact div_le_div_of_nonneg_right
      (Real.log_le_log pos (test_upper z (part x n))) (by positivity)
  rw [fractionalRate,blend,entropy_eq]
  change (1-1)*_ + 1 * Passage.exponent (coinTable hp) (testOp z) + ent p ≤ 0
  linarith

theorem direct_savings (k : Small z) (hp : Range p) (critical : CriticalEntropy (system z) p hp.1 hp.lt) :
    FractionalSavings (coinTable hp) (system z) 0 1 := by
  rcases (rate_nonpos k hp critical).lt_or_eq with h|h
  · exact Or.inl h
  refine Or.inr ⟨h,[false],?_⟩
  haveI := form_nontrivial (E := Point) (r := 1) (by simp [Point])
  have pos := norm_pos_iff.mpr (inj_nonzero (test_inj k false))
  have bound := test_upper z [false]
  rw [compare_product] at bound
  have eq : Projection.product (system z) [false] = (system z) false := by
    ext x : 1
    simp [Projection.product]
  rw [eq] at bound
  have wt : (coinTable hp).weight [false] = 1-p := by
    rw [Law.weight,Law.weight,mul_one]
    change (bias hp).real {false} = _
    rw [bias,coin_left]; rfl
  rw [wt,exteriorCost,blend,show Passage.cylinder (system z) [false] = (system z) false by
    simp [Passage.cylinder],sub_self,zero_mul,zero_add,one_mul,Real.exp_log pos]
  apply bound.trans_lt
  have hi : p ≤ 1/3 := hp.2
  linarith [k.contraction false]

theorem affine_source (k : Small z) (hp : Range p) :
    Stationary (source k hp) (coinTable hp) (system z) (shift z) := by
  have cont (i : Bool) : Measurable (act z [i]) := (act_continuous z [i]).measurable
  intro S hs
  exact invariant (bias hp) k.read (fun i => act z [i]) k.read_cont.measurable cont k.prepend _ hs

theorem direct_carrier (k : Small z) (a : Balance z p) :
    ∃ c > 0, ∃ X : ℕ → Set Point, (∀ j, IsCompact (X j)) ∧
      (source k a.1) (⋃ j, X j)ᶜ = 0 ∧
      Measure.mkMetric (Passage.gauge 1 c) (⋃ j, X j) = 0 := by
  have save := direct_savings k a.1 ((k.critical_iff a.1).mpr a)
  have dim : 0 + 1 ≤ Module.finrank ℝ Point := by simp [Point]
  obtain ⟨c,hc,h⟩ := save.uniform_carrier dim (by constructor <;> norm_num)
    (fun i => (k.bijective i).2)
  exact ⟨c,hc,by simpa using h (shift z) (source k a.1) (affine_source k a.1)⟩

end Critical.Cantor.Near
end
