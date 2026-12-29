import ProjectionBridge
import EuclideanVolumes
import FiniteCriterion

/-! Prove the critical gauge for the rational system using the finite
word criterion. No Zariski density or limit theorem for matrix products
is needed here. Norms are the concrete sup norms of the example. -/
noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open FlagRecovery.Barrier FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Address
namespace Critical.Cantor.Projection
open Walk Tree Quad Jets Fibre

variable {K : Set Point} {p : ℝ}

abbrev bias (hp : Range p) := coin ⟨p,hp.1.le⟩ (show (⟨p,hp.1.le⟩ : NNReal) ≤ 1 from hp.lt.le)

theorem bias_pos (hp : Range p) : ∀ i, 0 < (bias hp).real {i} := by
  intro i
  cases i
  · rw [bias,coin_left]
    exact sub_pos.mpr hp.lt
  · rw [bias,coin_right]
    exact hp.1

def coinTable (hp : Range p) := law (bias hp) (bias_pos hp)

theorem entropy_eq (hp : Range p) : (coinTable hp).entropy = ent p := by
  rw [Law.entropy,Fintype.sum_bool]
  change (bias hp).real {true} * -log ((bias hp).real {true}) +
    (bias hp).real {false} * -log ((bias hp).real {false}) = _
  rw [bias,coin_left,coin_right,ent]
  simp only [NNReal.coe_mk]
  ring

abbrev testOp (i : Bool) := pull 1 (matrices i)

theorem test_inj (i : Bool) : Function.Injective (testOp i) :=
  pull_injective _ (matrices_invertible i).2

theorem compare_product (w : Walk.Path) : prodOp testOp w = pull 1 (product matrices w) := by
  have eq : product matrices w = Passage.cylinder matrices w := by
    induction w with
    | nil => rfl
    | cons i u ih =>
      rw [product,ih]
      simp only [Passage.cylinder,List.map_cons,List.prod_cons]
      rfl
  rw [eq]
  clear eq
  induction w using List.reverseRecOn with
  | nil => simp [Passage.cylinder,pull_one,prodOp]
  | append_singleton w i ih => rw [cylinder_snoc,pull_mul,← ih,snoc]

theorem test_upper (w : Walk.Path) : ‖prodOp testOp w‖ ≤ ‖product matrices w‖ := by
  rw [compare_product]
  simpa only [pow_one] using pull_norm_bound 1
    (norm_nonneg (product matrices w)) (product matrices w).le_opNorm

theorem rate_nonpos (hp : Range p) (critical : CriticalEntropy matrices p hp.1 hp.lt) :
    fractionalRate (coinTable hp) matrices 0 1 ≤ 0 := by
  haveI := form_finite (E := Point) 1
  haveI := form_nontrivial (E := Point) (r := 1) (by simp [Point])
  obtain ⟨x,hx,hc⟩ := ((logarithm_window (bias hp) (bias_pos hp) test_inj).and critical).exists
  have cmp : Passage.exponent (coinTable hp) testOp ≤ -ent p := by
    apply le_of_tendsto_of_tendsto hx.limit hc
    filter_upwards with n
    have pos := norm_pos_iff.mpr (inj_nonzero (prod_inj test_inj (part x n)))
    exact div_le_div_of_nonneg_right
      (Real.log_le_log pos (test_upper (part x n))) (by positivity)
  rw [fractionalRate,blend,entropy_eq]
  change (1-1)*_ + 1 * Passage.exponent (coinTable hp) testOp + ent p ≤ 0
  linarith

theorem direct_savings (hp : Range p) (critical : CriticalEntropy matrices p hp.1 hp.lt) :
    FractionalSavings (coinTable hp) matrices 0 1 := by
  rcases (rate_nonpos hp critical).lt_or_eq with h|h
  · exact Or.inl h
  refine Or.inr ⟨h,[false],?_⟩
  haveI := form_nontrivial (E := Point) (r := 1) (by simp [Point])
  have pos := norm_pos_iff.mpr (inj_nonzero (test_inj false))
  have bound := test_upper [false]
  rw [compare_product] at bound
  have eq : product matrices [false] = matrices false := by
    ext x : 1
    simp [product]
  rw [eq] at bound
  have wt : (coinTable hp).weight [false] = 1-p := by
    rw [Law.weight,Law.weight,mul_one]
    change (bias hp).real {false} = _
    rw [bias,coin_left]; rfl
  rw [wt,exteriorCost,blend,show Passage.cylinder matrices [false] = matrices false by
    simp [Passage.cylinder],sub_self,zero_mul,zero_add,one_mul,Real.exp_log pos]
  apply bound.trans_lt
  have hi : p ≤ 1/3 := hp.2
  linarith [matrices_norm false]

theorem affine_source (k : Attractor K) (hp : Range p) :
    Stationary (source k hp) (coinTable hp) matrices offset := by
  have cont (i : Bool) : Measurable (branch i) := (word_cont [i]).measurable
  have eq (i : Bool) : (fun x => matrices i x + offset i) = branch i := by
    funext x
    rw [matrices,offset,partLin_apply,sub_add_cancel]
    rfl
  intro S hs
  simp only [eq]
  exact invariant (bias hp) (code k) branch (code_cont k).measurable cont
    (code_prepend k) _ hs

theorem direct_carrier (k : Attractor K) (hp : Range p) (rates : EqualRates K (source k hp) p) :
    ∃ c > 0, ∃ X : ℕ → Set Point, (∀ j, IsCompact (X j)) ∧ (source k hp) (⋃ j, X j)ᶜ = 0 ∧
      Measure.mkMetric (Passage.gauge 1 c) (⋃ j, X j) = 0 := by
  have save := direct_savings hp (symbolic_rate k hp rates)
  have dim : 0 + 1 ≤ Module.finrank ℝ Point := by simp [Point]
  obtain ⟨c,hc,h⟩ := save.uniform_carrier dim (by constructor <;> norm_num)
    (fun i => (matrices_invertible i).2)
  haveI := source_prob k hp
  exact ⟨c,hc,by simpa using h offset (source k hp) (affine_source k hp)⟩

end Critical.Cantor.Projection
