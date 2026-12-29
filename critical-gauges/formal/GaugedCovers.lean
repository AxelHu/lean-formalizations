import IteratedGains
import FiniteGeometry
import ExteriorCosts

/-! ### GaugeMeasure -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric
open scoped ENNReal

/-- Gauge in natural logarithms. For 0 < r < exp(-e) the extra
    factor is exp(c sqrt(log(1/r) log log log(1/r))). -/
def gauge (s c : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  r ^ s * ENNReal.ofReal (Real.exp (c*wave (-Real.log r.toReal)))

def chargeAt (s c x : ℝ) := Real.exp (s*Real.log x + c*wave (-Real.log x))

theorem gauge_real (s c : ℝ) {x : ℝ} (pos : 0 < x) :
    gauge s c (ENNReal.ofReal x) = ENNReal.ofReal (chargeAt s c x) := by
  rw [gauge,ENNReal.toReal_ofReal pos.le,chargeAt,Real.exp_add,ENNReal.ofReal_mul
    (Real.exp_pos _).le]
  rw [mul_comm s,← Real.rpow_def_of_pos pos,ENNReal.ofReal_rpow_of_pos pos]

theorem gauge_lower (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ≥0∞) :
    x^s ≤ gauge s c x := by
  apply le_mul_of_one_le_right (zero_le _)
  exact (ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal
    (Real.one_le_exp (mul_nonneg hc (wave_nonneg _)))))

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem gauge_dominates (s : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (hausdorffMeasure s : Measure E) ≤ Measure.mkMetric (gauge s c) :=
  Measure.mkMetric_mono (Filter.Eventually.of_forall (gauge_lower s hc))

end Passage
end FlagRecovery.Barrier
end

/-! ### PricedCover -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open MeasureTheory Metric
open scoped ENNReal

variable {E : Type*} [MetricSpace E]

/-- The covering cost can be specified by an arbitrary gauge. -/
def Priced (gaugeFn : ℝ≥0∞ → ℝ≥0∞) (X : Set E) (M : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (t : J → Set E), X ⊆ ⋃ j, t j ∧
    ∑ j, gaugeFn (ediam (t j)) ≤ ENNReal.ofReal M

namespace Priced

variable {gaugeFn : ℝ≥0∞ → ℝ≥0∞} {X Y : Set E} {M N : ℝ}

theorem empty (gaugeFn : ℝ≥0∞ → ℝ≥0∞) (M : ℝ) : Priced gaugeFn (∅ : Set E) M :=
  ⟨Empty,inferInstance,Empty.elim,Set.empty_subset _,by simp⟩

theorem mono (h : Priced gaugeFn X M) (le : M ≤ N) : Priced gaugeFn X N := by
  obtain ⟨J,inst,t,sub,b⟩ := h
  exact ⟨J,inst,t,sub,b.trans (ENNReal.ofReal_le_ofReal le)⟩

theorem union (h : Priced gaugeFn X M) (g : Priced gaugeFn Y N) (hm : 0 ≤ M) (hn : 0 ≤ N) :
    Priced gaugeFn (X ∪ Y) (M+N) := by
  obtain ⟨J,instJ,t,sub,b⟩ := h
  obtain ⟨K,instK,u,sub',b'⟩ := g
  refine ⟨J ⊕ K,inferInstance,Sum.elim t u,?_,?_⟩
  · rintro x (hx|hy)
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (sub hx)
      exact Set.mem_iUnion.mpr ⟨Sum.inl j,hj⟩
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (sub' hy)
    exact Set.mem_iUnion.mpr ⟨Sum.inr k,hk⟩
  rw [Fintype.sum_sum_type, ENNReal.ofReal_add hm hn]
  exact add_le_add b b'

theorem finite_union {I : Type*} (s : Finset I) (A : I → Set E) (c : I → ℝ)
    (pos : ∀ i, 0 ≤ c i) (h : ∀ i, Priced gaugeFn (A i) (c i)) :
    Priced gaugeFn (⋃ i ∈ s, A i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (empty (E := E) gaugeFn 0)
  | @insert i s hi ih =>
    rw [sum_insert hi,Finset.set_biUnion_insert]
    exact (h i).union ih (pos i) (sum_nonneg fun j _ => pos _)

theorem all {I : Type*} [Fintype I] (A : I → Set E) (c : I → ℝ)
    (pos : ∀ i, 0 ≤ c i) (h : ∀ i, Priced gaugeFn (A i) (c i)) :
    Priced gaugeFn (⋃ i, A i) (∑ i, c i) := by
  simpa using finite_union univ A c pos h

end Priced
end Passage
end FlagRecovery.Barrier
end

/-! ### GaugeLimit -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {s c : ℝ}

theorem gauge_null {X : Set E} (hs : 0 < s) (hc : 0 ≤ c) {a : ℕ → ℝ}
    (pos : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ n, ∃ Y, X ⊆ Y ∧ Priced (gauge s c) Y (min (a n) (a n ^ s))) :
    Measure.mkMetric (gauge s c) X = 0 := by
  choose Y sub cov using h
  choose J inst t contained bill using cov
  letI (n : ℕ) : Fintype (J n) := inst n
  let b := fun n => ENNReal.ofReal (a n)
  have lim : Tendsto b atTop (𝓝 0) := by
    simpa only [b, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ha
  have price (n : ℕ) : ∑ j, gauge s c (ediam (t n j)) ≤ b n :=
    (bill n).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have mesh (n : ℕ) (j : J n) : ediam (t n j) ≤ b n := by
    apply (ENNReal.rpow_le_rpow_iff hs).mp
    have z := (gauge_lower s hc (ediam (t n j))).trans
      (single_le_sum (f := fun i => gauge s c (ediam (t n i)))
        (fun _ _ => bot_le) (mem_univ j))
    refine z.trans ((bill n).trans ?_)
    unfold b
    rw [ENNReal.ofReal_rpow_of_pos (pos n)]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  refine le_antisymm ?_ bot_le
  apply (mkMetric_le_liminf_sum X b lim t (Eventually.of_forall mesh)
    (Eventually.of_forall fun n => (sub n).trans (contained n)) (gauge s c)).trans
  exact (liminf_le_liminf (Eventually.of_forall price)).trans_eq lim.liminf_eq

end Passage
end FlagRecovery.Barrier
end

/-! ### BallCharge -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

theorem ball_diameter (x : E) {h : ℝ} (hh : 0 < h) :
    ediam (closedBall x h) = ENNReal.ofReal (2*h) := by
  rw [← diam_closedBall_eq x hh.le,diam]
  exact (ENNReal.ofReal_toReal isBounded_closedBall.ediam_ne_top).symm

theorem priced_balls (s c : ℝ) {J : Type} [Fintype J] (z : J → E)
    {h M : ℝ} (ph : 0 < h) (b : E) {X : Set E}
    (cover : ∀ x ∈ X, ∃ j, ‖x-z j‖ ≤ h)
    (price : (Fintype.card J:ℝ)*chargeAt s c (2*h) ≤ M) :
    Priced (gauge s c) ((fun x => x+b) '' X) M := by
  refine ⟨J,inferInstance,fun j => closedBall (z j+b) h,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,hj⟩ := cover x hx
    exact Set.mem_iUnion.mpr ⟨j,by rw [mem_closedBall,dist_add_right,dist_eq_norm];exact hj⟩
  simp only [ball_diameter _ ph,gauge_real s c (show 0 < 2*h by positivity)]
  rw [sum_const,card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal price

end Passage
end FlagRecovery.Barrier
end

/-! ### GaugeCompact -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {s c : ℝ}
    {μ : Measure E} [IsProbabilityMeasure μ]

/-- Simultaneously small cost and small discarded mass. -/
def SmallGauge (μ : Measure E) (s c : ℝ) : Prop :=
  ∀ ε a : ℝ, 0 < ε → 0 < a → ∃ X : Set E,
    IsCompact X ∧ Priced (gauge s c) X a ∧ μ.real Xᶜ ≤ ε

/-- There is a compact null carrier after discarding any prescribed
    positive probability. No local finiteness of Hausdorff measure is used. -/
theorem SmallGauge.compact_null (h : SmallGauge μ s c) (hs : 0 < s) (hc : 0 ≤ c) {ε : ℝ} (he : 0 < ε) :
    ∃ X : Set E, IsCompact X ∧ Measure.mkMetric (gauge s c) X = 0 ∧
      μ Xᶜ ≤ ENNReal.ofReal ε := by
  let a (n : ℕ) : ℝ := (1/2:ℝ)^n
  let e (n : ℕ) := (ε/2)*a n
  have pos (n) : 0 < a n := by unfold a; positivity
  have lim : Tendsto a atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  have ep (n) : 0 < e n := mul_pos (half_pos he) (pos _)
  choose X comp cov small using fun n => h (e n) (min (a n) (a n ^ s)) (ep n)
    (lt_min (pos _) (Real.rpow_pos_of_pos (pos n) _))
  refine ⟨⋂ n, X n,(comp 0).of_isClosed_subset (isClosed_iInter fun n =>
    (comp n).isClosed) (Set.iInter_subset X 0),?_,?_⟩
  · exact gauge_null hs hc pos lim
      (fun n => ⟨X n,Set.iInter_subset X n,cov n⟩)
  have sum : Summable e :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have eq : ∑' n, e n = ε := by
    unfold e a
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [Set.compl_iInter]
  apply (measure_iUnion_le _).trans
  calc
    _ ≤ ∑' n, ENNReal.ofReal (e n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      exact (ENNReal.ofReal_toReal (measure_ne_top μ (X n)ᶜ)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (small n))
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (ep n).le) sum,eq]

theorem SmallGauge.carrier (h : SmallGauge μ s c) (hs : 0 < s) (hc : 0 ≤ c) :
    ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧
      μ (⋃ j, X j)ᶜ = 0 ∧ Measure.mkMetric (gauge s c) (⋃ j, X j) = 0 := by
  let a (n : ℕ) : ℝ := (1/2:ℝ)^n
  have lim : Tendsto a atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  choose X comp zero small using fun n => h.compact_null hs hc
    (show 0 < a n by unfold a; positivity)
  refine ⟨X,comp,le_antisymm ?_ bot_le,measure_iUnion_null zero⟩
  have lim' := ENNReal.tendsto_ofReal lim
  rw [ENNReal.ofReal_zero] at lim'
  exact ge_of_tendsto lim' (Eventually.of_forall fun n =>
    (measure_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion X n))).trans (small n))

end Passage
end FlagRecovery.Barrier
end

/-! ### DiameterPrice -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric
open scoped ENNReal

variable {r : ℕ} {D d c K R t h n M : ℝ}

def radiusFactor (r : ℕ) (R : ℝ) := 2^r * (factor r * R^r)

theorem radiusFactor_pos (r : ℕ) (hr : 0 < R) : 0 < radiusFactor r R := by
  have v := factor_pos r
  unfold radiusFactor; positivity

def overhead (r : ℕ) (R : ℝ) :=
  max (Real.log (radiusFactor r R)) (Real.log (radiusFactor (r+1) R))

theorem log_price (r : ℕ) {J : ℝ} (pj : 0 < J) (ph : 0 < h)
    (pr : 0 < R) (pm : 0 < M) (paid : J*h^r ≤ factor r * (M*R^r)) :
    Real.log J + r*Real.log (2*h) ≤ Real.log (radiusFactor r R) + Real.log M := by
  have bound : J*(2*h)^r ≤ radiusFactor r R * M := by
    rw [mul_pow,radiusFactor]
    linarith [mul_le_mul_of_nonneg_left paid (show 0 ≤ (2:ℝ)^r by positivity)]
  have u := Real.log_le_log (by positivity) bound
  rwa [Real.log_mul pj.ne' (by positivity),Real.log_pow,
    Real.log_mul (radiusFactor_pos r pr).ne' pm.ne'] at u

theorem Pays.total (pay : Pays t D d c K)
    (pn : 0 ≤ n) {A B J : ℝ} (pa : 0 < A) (pb : 0 < B) (pj : 0 < J)
    (ph : 0 < h) (pr : 0 < R)
    (gap : Real.log A - Real.log B ≤ D*n)
    (left : J*h^r ≤ factor r * (A*R^r))
    (right : J*h^(r+1) ≤ factor (r+1) * (B*R^(r+1))) :
    J * chargeAt (r+t) c (2*h) ≤
      Real.exp (overhead r R + blend t (Real.log A) (Real.log B) + d*wave n + K) := by
  have l := (log_price r pj ph pr pa left).trans
      (add_le_add_left (le_max_left _ (Real.log (radiusFactor (r+1) R))) _)
  have v := (log_price (r+1) pj ph pr pb right).trans
      (add_le_add_left (le_max_right (Real.log (radiusFactor r R)) _) _)
  rw [Nat.cast_succ] at v
  have j := pay n pn _ _ (overhead r R) _ (-Real.log (2*h)) gap l
    (by unfold overhead;linarith)
  rw [chargeAt,← Real.exp_log pj,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end Passage
end FlagRecovery.Barrier
end

/-! ### CylinderPrice -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric
open scoped ENNReal

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {p : Law I} {A : I → E →L[ℝ] E}

variable {D d K t c R : ℝ}

variable [Nontrivial E]

theorem priced_image (B : E →L[ℝ] E) (b : E) {n : ℝ} (pn : 0 ≤ n)
    (pay : Pays t D d c K) (p0 : 0 < ‖pull r B‖) (p1 : 0 < ‖pull (r+1) B‖)
    (gap : Real.log ‖pull r B‖ - Real.log ‖pull (r+1) B‖ ≤ D*n)
    {X : Set E} (comp : IsCompact X) (ne : X.Nonempty) (pr : 0 < R)
    (rad : ∀ x ∈ X, ‖x‖ ≤ R) :
    Priced (gauge (r+t) c) ((fun x => B x + b) '' X)
      (Real.exp (overhead r R + blend t (Real.log ‖pull r B‖)
        (Real.log ‖pull (r+1) B‖) + d*wave n + K)) := by
  have q := adjacent_cover r (comp.image B.continuous) (ne.image B)
    (mul_pos p0 (pow_pos pr _)) (mul_pos p1 (pow_pos pr _))
    (cap_image r B rad pr.le le_rfl) (cap_image (r+1) B rad pr.le le_rfl)
  obtain ⟨J,inst,z,h,ph,nz,cov,lo,hi⟩ := q
  rw [← Set.image_image (fun x => x+b) B]
  exact priced_balls _ _ z ph b cov
    (pay.total pn p0 p1 (by positivity) ph pr gap lo hi)

omit [Nontrivial E] in
theorem pull_norm_pos [Nontrivial (Form E r)] (p : Law I)
    (onto : ∀ i, Function.Surjective (A i)) (w : List I) :
    0 < ‖pull r (cylinder A w)‖ := by
  rw [cylinder_norm p]
  exact mul_pos (p.weight_pos _) (norm_pos_iff.mpr
    (inj_nonzero (prod_inj (weighted_inj p onto r) w)))

theorem stopped_price [Nontrivial (Form E r)] [Nontrivial (Form E (r+1))]
    (p : Law I) (onto : ∀ i, Function.Surjective (A i))
    (pay : Pays t D d c K) (w : List I) (b : E)
    (gap : Real.log ‖pull r (cylinder A w)‖ -
      Real.log ‖pull (r+1) (cylinder A w)‖ ≤ D*w.length)
    {X : Set E} (comp : IsCompact X) (ne : X.Nonempty) (pr : 0 < R)
    (rad : ∀ x ∈ X, ‖x‖ ≤ R)
    {m : ℝ} (pm : 0 < m) (hit : barrier (fraction p A r t) d
      (overhead r R + K - Real.log m) w ≤ 0) :
    Priced (gauge (r+t) c) ((fun x => cylinder A w x + b) '' X) (p.weight w * m) := by
  apply (priced_image (cylinder A w) b (Nat.cast_nonneg w.length) pay
    (pull_norm_pos p onto w) (pull_norm_pos p onto w) gap comp ne pr rad).mono
  apply (Real.le_log_iff_exp_le (mul_pos (p.weight_pos w) pm)).mp
  rw [Real.log_mul (p.weight_pos w).ne' pm.ne',log_cylinder p onto,log_cylinder p onto]
  unfold barrier fraction blend at hit
  unfold blend
  linarith

end Passage
end FlagRecovery.Barrier
end
