import ProjectionSeparation
import CriticalFinal

/-! A check at the level of the product distribution and the actual
operator norm in the chosen coordinates. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
namespace Critical.Cantor.Projection
open Walk Tree Quad Jets Fibre

def product (L : System) : Path → End
  | [] => ContinuousLinearMap.id ℝ Point
  | i :: w => (L i).comp (product L w)

def binary (p : ℝ) (hp : 0 < p) (pp : p < 1) : Measure Stream :=
  Measure.infinitePi fun _ : ℕ => coin ⟨p,hp.le⟩ (show (⟨p,hp.le⟩ : NNReal) ≤ 1 from pp.le)

def CriticalEntropy (L : System) (p : ℝ) (hp : 0 < p) (pp : p < 1) :=
  ∀ᵐ x ∂binary p hp pp,
    Tendsto (fun n : ℕ => log ‖product L (part x n)‖ / n) atTop (𝓝 (-ent p))

def Addresses (L : System) (t : Bool → Point) (codingMap : Stream → Point) :=
  Continuous codingMap ∧ ∀ x, Tendsto (fun n : ℕ => affineWord L t (part x n) 0) atTop (𝓝 (codingMap x))

theorem concrete_product (w : Path) : product matrices w = partLin w := by
  induction w with
  | nil =>
    ext x : 1
    simp [product,partLin_apply,word]
  | cons i w ih =>
    rw [product,ih,show i::w = [i]++w from rfl,linear_append]
    rfl

theorem operator (w : Path) : ‖partLin w‖ = op w := by
  refine le_antisymm ?_ ((actual w).2 ?_)
  · apply ContinuousLinearMap.opNorm_le_bound _
      ((size_pos w).le.trans (op_comp w).1)
    intro x
    rw [partLin_apply,← dist_eq_norm,← dist_zero_right x]
    exact (actual w).1 x 0
  intro x y
  have b := (partLin w).le_opNorm (x-y)
  rwa [map_sub,partLin_apply,partLin_apply,sub_sub_sub_cancel_right,
    ← dist_eq_norm,← dist_eq_norm] at b

variable {K : Set Point} {p : ℝ}

theorem addresses (k : Attractor K) : Addresses matrices offset (code k) := by
  refine ⟨code_cont k,?_⟩
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (61:ℝ)/100)
    (by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n hn
  obtain ⟨y,hy,e⟩ := code_mem k x n
  rw [affine_word,← e]
  have d := (word_dist (part x n) 0 y).trans (mul_le_mul_of_nonneg_left
    ((dist_comm _ _).le.trans (k.bounded y hy)) (by positivity))
  rw [part_length] at d
  exact d.trans_lt ((lt_div_iff₀ (by norm_num : (0:ℝ) < 3)).mp hn)

theorem symbolic_rate (k : Attractor K) (hp : Range p) (rates : EqualRates K (source k hp) p) :
    CriticalEntropy matrices p hp.1 hp.lt := by
  have h : ∀ᵐ x ∂binary p hp.1 hp.lt,
      (∃ w, Reads K (code k x) w) ∧ ∀ w, Reads K (code k x) w →
        tends (fun v => log ((source k hp).real (cyl K v))) w (-ent p) ∧
        tends (fun v => log (op v)) w (-ent p) :=
    ae_of_ae_map (code_cont k).measurable.aemeasurable rates
  filter_upwards [h] with x hx
  have a := (hx.2 (part x) fun n => ⟨part_length x n,code_mem k x n⟩).2
  simp_rw [concrete_product,operator]
  exact a

end Critical.Cantor.Projection
end
