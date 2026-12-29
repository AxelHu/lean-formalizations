import FirstHits
import IntegralCarrier
import GaugedCovers
import ExteriorCosts
import BarrierEstimates
import OperatorGrowth
import UpperControls

/-! ### PricedStop -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric
open scoped ENNReal

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {p : Law I} {A : I → E →L[ℝ] E}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {b : I → E} {m ε : ℝ}

/-- The content is the sum of the prices of stopped cylinders.
    The unstopped probability is charged solely to the missing mass. -/
theorem Stationary.priced_stop (stat : Stationary μ p A b) {H : List I → ℝ}
    {g : ℝ≥0∞ → ℝ≥0∞} {K : Set E} (comp : IsCompact K)
    (tail : μ.real Kᶜ ≤ ε) (pm : 0 < m)
    (paid : ∀ w, H w ≤ 0 → ∀ y, Priced g
      ((fun x => cylinder A w x + y) '' K) (p.weight w*m))
    (n : ℕ) (u : List I) (y : E) :
    ∃ X, IsCompact X ∧ Priced g X (p.weight u*m) ∧
      μ.real ((fun x => cylinder A u x + y) ⁻¹' Xᶜ) ≤ ε + (history p).live H n u := by
  induction n generalizing u y with
  | zero =>
    simp only [Chain.live]
    split
    · exact ⟨∅,isCompact_empty,Priced.empty _ _,measureReal_le_one.trans
        (le_add_of_nonneg_left (measureReal_nonneg.trans tail))⟩
    next stop =>
      refine ⟨_,comp.image ((cylinder A u).continuous.add (continuous_const (y := y))),
        paid u (le_of_not_gt stop) y,?_⟩
      rw [add_zero]
      refine le_trans (measureReal_mono ?_) tail
      intro x hx h
      exact hx (Set.mem_image_of_mem _ h)
  | succ n ih =>
    simp only [Chain.live]
    split
    next go =>
      choose Y compact bill mass using fun i => ih (u++[i]) (cylinder A u (b i)+y)
      let X := ⋃ i, Y i
      have hX : IsCompact X := isCompact_iUnion compact
      have charge := Priced.all (gaugeFn := g) Y (fun i => p.p i * (p.weight u*m))
        (fun i => mul_nonneg (p.pos i).le (mul_pos (p.weight_pos _) pm).le)
        (fun i => by
          change Priced g (Y i) (p.p i * (p.weight u*m))
          rw [← mul_assoc,mul_comm (p.p i),← p.weight_snoc];exact bill i)
      rw [← sum_mul,p.total,one_mul] at charge
      refine ⟨X,hX,charge,?_⟩
      have meas : Measurable (fun x => cylinder A u x + y) := ((cylinder A u).continuous.add (continuous_const (y := y))).measurable
      rw [stat _ (meas hX.measurableSet.compl)]
      calc
        _ ≤ ∑ i, p.p i * (ε + (history p).live H n (u++[i])) := by
          apply sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (p.pos i).le
          refine le_trans (measureReal_mono ?_) (mass i)
          intro x hx
          change cylinder A u (A i x+b i)+y ∉ X at hx
          change cylinder A (u++[i]) x+(cylinder A u (b i)+y) ∉ Y i
          rw [cylinder_snoc,ContinuousLinearMap.mul_apply]
          rw [map_add,add_assoc] at hx
          exact fun bad => hx (Set.mem_iUnion.mpr ⟨i,bad⟩)
        _ = _ := by
          simp only [mul_add,sum_add_distrib,← sum_mul,p.total,one_mul]
          rfl
    next stop =>
      refine ⟨_,comp.image ((cylinder A u).continuous.add (continuous_const (y := y))),
        paid u (le_of_not_gt stop) y,?_⟩
      rw [add_zero]
      refine le_trans (measureReal_mono ?_) tail
      intro x hx h
      exact hx (Set.mem_image_of_mem _ h)

end Passage
end FlagRecovery.Barrier
end

/-! ### FractionalCarrier -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric
open scoped ENNReal

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {p : Law I} {A : I → E →L[ℝ] E}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {b : I → E} {m ε : ℝ}

variable [FiniteDimensional ℝ E] {D d K t c : ℝ}

theorem Stationary.small_gauge [Nontrivial E] [Nontrivial (Form E r)]
    [Nontrivial (Form E (r+1))] (stat : Stationary μ p A b)
    (onto : ∀ i, Function.Surjective (A i))
    (gap : ∀ w, Real.log ‖pull r (cylinder A w)‖ -
      Real.log ‖pull (r+1) (cylinder A w)‖ ≤ D*w.length)
    (pay : Pays t D d c K)
    (exit : ∀ a ε : ℝ, 0 < ε → ∃ n,
      (history p).live (barrier (fraction p A r t) d a) n [] < ε) :
    SmallGauge μ (r+t) c := by
  intro ε m he pm
  obtain ⟨Y,comp,tail⟩ := Row.tight (μ := μ) _ (half_pos he)
  obtain ⟨l,hY⟩ := comp.isBounded.subset_closedBall 0
  let R := max l 1
  have pr : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  let L := closedBall (0:E) R
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have small : μ.real Lᶜ ≤ ε/2 :=
    (measureReal_mono (Set.compl_subset_compl.mpr
      (hY.trans (closedBall_subset_closedBall (le_max_left l 1))))).trans tail
  have rad (x) (hx : x ∈ L) : ‖x‖ ≤ R := by
    rwa [mem_closedBall, dist_zero_right] at hx
  have ne : L.Nonempty := ⟨0,mem_closedBall_self pr.le⟩
  obtain ⟨n,hn⟩ := exit (overhead r R+K-Real.log m) _ (half_pos he)
  obtain ⟨X,hX,bill,miss⟩ := stat.priced_stop
    (H := barrier (fraction p A r t) d (overhead r R+K-Real.log m))
    (g := gauge (r+t) c) (isCompact_closedBall _ _) small pm
    (fun w hit y => stopped_price p onto pay w y (gap w)
      (isCompact_closedBall _ _) ne pr rad pm hit) n [] 0
  refine ⟨X,hX,by simpa [Law.weight] using bill,?_⟩
  have bound := miss.trans (le_of_lt (add_lt_add_right hn (ε/2)))
  rw [add_halves] at bound
  simpa [cylinder] using bound

/-- The gauge constant can be fixed before choosing translations or
    a stationary probability. All spaces carry their given norm. -/
theorem FractionalSavings.uniform_carrier (hr : r+1 ≤ Module.finrank ℝ E)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (onto : ∀ i, Function.Surjective (A i))
    (h : FractionalSavings p A r t) :
    ∃ c > 0, ∀ (b : I → E) (μ : Measure E) [IsProbabilityMeasure μ],
      Stationary μ p A b →
        ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧ μ (⋃ j, X j)ᶜ = 0 ∧
          Measure.mkMetric (gauge (r+t) c) (⋃ j, X j) = 0 := by
  haveI : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  haveI := form_nontrivial (E := E) (r := r) (by omega)
  haveI := form_nontrivial (E := E) hr
  obtain ⟨D,hD,gap⟩ := adjacent_gap (r := r) p onto
  obtain ⟨d,hd,hit⟩ := fractional_depth p onto ⟨ht.1.le,ht.2⟩ h
  obtain ⟨c,pc,K,_,pay⟩ := balance ht hD hd
  exact ⟨c,pc,fun _ _ _ stat => (stat.small_gauge onto gap pay hit).carrier
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ht.1) pc.le⟩

end Passage
end FlagRecovery.Barrier
end

/-! ### StrictGauge -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I : Type*} [Fintype I] {p : Law I}
    {f g : List I → ℝ} {a b : ℝ} {k : ℕ}

theorem UpperRate.any_barrier (h : UpperRate p f a) (ha : a < 0)
    {d : ℝ} (pd : 0 < d) (A ε : ℝ) (he : 0 < ε) :
    ∃ n, (history p).live (barrier f d A) n [] < ε := by
  have v : UpperRate p (center f (a/2)) (a/2) := by
    rw [UpperRate,show center (center f (a/2)) (a/2) = center f a by
      funext w;unfold center;ring]
    exact h
  have pa : a/2 < 0 := by linarith
  obtain ⟨c,hc,x⟩ := (v.control pa.le).deep (v.strict pa)
  obtain ⟨K,_,slope⟩ := wave_slope (show 0 < -a/(2*d) from
      div_pos (neg_pos.mpr ha) (by positivity))
  obtain ⟨n,hn⟩ := x (A+d*K) ε he
  refine ⟨n,lt_of_le_of_lt (live_mono _ ?_ n []) hn⟩
  intro w hw
  have u := mul_le_mul_of_nonneg_left (slope _ (Nat.cast_nonneg w.length)) pd.le
  rw [mul_add,← mul_assoc,show d*(-a/(2*d)) = -a/2 by field_simp] at u
  unfold barrier at hw ⊢
  unfold center
  linarith [mul_nonneg hc.le (wave_nonneg w.length)]

open MeasureTheory Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {A : I → E →L[ℝ] E} {t : ℝ} {r : ℕ}

/-- Strictly below the critical rate, each gauge coefficient works. -/
theorem strict_carrier (hr : r+1 ≤ Module.finrank ℝ E)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (onto : ∀ i, Function.Surjective (A i))
    (h : fractionalRate p A r t < 0) (c : ℝ) (pc : 0 < c)
    (b : I → E) (μ : Measure E) [IsProbabilityMeasure μ] (stat : Stationary μ p A b) :
    ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧ μ (⋃ j, X j)ᶜ = 0 ∧
      Measure.mkMetric (gauge (r+t) c) (⋃ j, X j) = 0 := by
  haveI : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  haveI := form_nontrivial (E := E) (r := r) (by omega)
  haveI := form_nontrivial (E := E) hr
  obtain ⟨D,hD,gap⟩ := adjacent_gap (r := r) p onto
  have pd := zero_lt_one.trans_le hD
  obtain ⟨K,_,pay⟩ := fixed_balance ht hD pc
  have x := fractional_control p onto (r := r) (t := t) ⟨ht.1.le,ht.2⟩
  exact (stat.small_gauge onto gap pay (x.any_barrier h (by positivity))).carrier
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ht.1) pc.le

end Passage
end FlagRecovery.Barrier
end

/-! ### VisibleRow -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Filter Topology

variable {I J : Type*} [Fintype I] (p : Law I) (v : I → J)

open scoped Classical in
def rowMass (p : Law I) (v : I → J) (j : J) :=
  ∑ i, if v i = j then p.p i else 0

def conditionalWeight (p : Law I) (v : I → J) (i : I) :=
  p.p i / rowMass p v (v i)

theorem row_pos (i : I) : 0 < rowMass p v (v i) := by
  classical
  unfold rowMass
  refine lt_of_lt_of_le (p.pos i) ?_
  have h := single_le_sum (s := univ) (f := fun l => if v l = v i then p.p l else 0)
    (fun l _ => by by_cases e : v l = v i <;> simp [e,(p.pos l).le]) (mem_univ i)
  simpa only [if_pos rfl] using h

theorem conditional_pos (i : I) : 0 < conditionalWeight p v i :=
  div_pos (p.pos i) (row_pos p v i)

open scoped Classical in
/-- Empty rows are allowed. -/
theorem conditional_sum (j : J) :
    (∑ i, if v i = j then conditionalWeight p v i else 0) ≤ 1 := by
  have h (i : I) : (if v i = j then conditionalWeight p v i else 0) =
      (if v i = j then p.p i else 0) / rowMass p v j := by
    by_cases e : v i = j <;> simp [e,conditionalWeight]
  simp only [h,div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  change rowMass p v j / rowMass p v j ≤ 1
  rcases eq_or_ne (rowMass p v j) 0 with eq|ne
  · simp [eq]
  exact (div_self ne).le

def conditionalWord (p : Law I) (v : I → J) : List I → ℝ
  | [] => 1
  | i::w => conditionalWeight p v i * conditionalWord p v w

theorem word_positive (w : List I) : 0 < conditionalWord p v w := by
  induction w with
  | nil => exact one_pos
  | cons i w ih => exact mul_pos (conditional_pos p v _) ih

theorem conditional_snoc (w : List I) (i : I) :
    conditionalWord p v (w++[i]) = conditionalWord p v w * conditionalWeight p v i := by
  induction w with
  | nil => simp [conditionalWord]
  | cons l w ih => simp [conditionalWord,ih,mul_assoc]

def conditionalEntropy (p : Law I) (v : I → J) :=
  ∑ i, p.p i * (-Real.log (conditionalWeight p v i))

theorem conditional_chain :
    conditionalEntropy p v = p.entropy + ∑ i, p.p i * Real.log (rowMass p v (v i)) := by
  rw [conditionalEntropy,Law.entropy,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [conditionalWeight,Real.log_div (p.pos _).ne' (row_pos p v i).ne']
  ring

end Passage
end FlagRecovery.Barrier
end

/-! ### VisibleRate -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open Metric

variable {I J E : Type*} [Fintype I] {p : Law I} {v : I → J}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : I → E →L[ℝ] E} {b : I → E} {r : ℕ} {t : ℝ}

def signal (p : Law I) (v : I → J) :=
  wordSum (fun i => Real.log (rowMass p v (v i)))

theorem signal_weight (p : Law I) (v : I → J) (w : List I) :
    Real.log (conditionalWord p v w) = Real.log (p.weight w) - signal p v w := by
  induction w with
  | nil => simp [Law.weight,conditionalWord,signal,wordSum]
  | cons i w ih =>
    rw [conditionalWord,Law.weight,Real.log_mul (conditional_pos p v i).ne'
        (word_positive p v w).ne',Real.log_mul (p.pos i).ne' (p.weight_pos w).ne',
      ih,conditionalWeight,Real.log_div (p.pos i).ne' (row_pos p v i).ne']
    simp only [signal,wordSum,List.map_cons,List.sum_cons]
    ring

def observedCost (p : Law I) (v : I → J) (A : I → E →L[ℝ] E) (r : ℕ)
    (t : ℝ) (w : List I) := fraction p A r t w + signal p v w

def observedRate (p : Law I) (v : I → J) (A : I → E →L[ℝ] E) (r : ℕ) (t : ℝ) :=
  blend t (exponent p (fun i => pull r (A i))) (exponent p (fun i => pull (r+1) (A i)))
    + conditionalEntropy p v

/-- Each letter may include both the input map and its visible mark.
    Coincident maps and zero-mass rows of marks cause no difficulty. -/
def ObservedSavings (p : Law I) (v : I → J) (A : I → E →L[ℝ] E) (r : ℕ) (t : ℝ) :=
  observedRate p v A r t < 0 ∨
    (observedRate p v A r t = 0 ∧
      ∃ w, exteriorCost r t (cylinder A w) < conditionalWord p v w)

variable [Nontrivial (Form E r)] [Nontrivial (Form E (r+1))]

theorem observed_ratio (p : Law I) (v : I → J) (onto : ∀ i, Function.Surjective (A i))
    (t : ℝ) (w : List I) :
    Real.log (exteriorCost r t (cylinder A w)) =
      Real.log (conditionalWord p v w) + observedCost p v A r t w := by
  rw [volume_ratio p onto,Real.log_mul (p.weight_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp,signal_weight,observedCost]
  ring

variable [FiniteDimensional ℝ E]

theorem observed_control (p : Law I) (v : I → J) (onto : ∀ i, Function.Surjective (A i))
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    UpperRate p (observedCost p v A r t) (observedRate p v A r t) := by
  rw [observedRate,conditional_chain,← add_assoc]
  exact (fractional_control p onto (r := r) ht).add (UpperRate.wordSum p _)

theorem ObservedSavings.deep (test : ObservedSavings p v A r t)
    (onto : ∀ i, Function.Surjective (A i)) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Deep p (observedCost p v A r t) := by
  have rate := observed_control p v onto (r := r) ht
  rcases test with low|⟨eq,w,win⟩
  · exact (rate.control low.le).deep (rate.strict low)
  have l := Real.log_lt_log (show 0 < exteriorCost r t (cylinder A w) from Real.exp_pos _) win
  rw [observed_ratio p v onto] at l
  exact (rate.control eq.le).deep ⟨w,by linarith⟩

end Passage
end FlagRecovery.Barrier
end
