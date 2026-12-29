import NearbySteps

/-! Iterate conditional estimates without independence between steps. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff ENNReal NNReal
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre Tree Critical.Fine

variable {data : Params}

open Critical.Fine.Budget

variable {p : ℝ} {g : Point → ℝ} {R t u a b : ℝ}
  {n m M N : ℕ} {w : Path} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem last_step (k : Small data) (hp : Range p)
    (bg : BoundedReading data k.limitSet g R) (ht : 0 < t) (hw : Stop data n w)
    (bound : ν.real (tube data g w n R) ≤ exp (-b)) (step : n ≤ N) (close : N ≤ n+M) :
    event data (source k hp) (Fibre.test g ν (zoom N) a) w ≤ Budget.score N n M a b t := by
  by_cases h : b ≤ a
  · exact measureReal_le_one.trans (terminal close ht h)
  have empty : ∀ x ∈ k.limitSet, act data w x ∉ Fibre.test g ν (zoom N) a := by
    intro x hx
    have c := (measureReal_mono (μ := ν) (bg.enclose hw step hx)).trans bound
    exact not_lt.mpr (c.trans (exp_le_exp.mpr (neg_le_neg (le_of_not_ge h))))
  rw [event_empty k hp empty]
  exact (Budget.score_pos _ _ _ _ _ _).le

theorem charge (k : Small data) (hp : Range p)
    (bg : BoundedReading data k.limitSet g R) (hw : Stop data n w)
    (heavy_ball : ¬ ν.real (tube data g w n R) ≤ exp (-b)) :
    event data (source k hp) (Fibre.test g ν (2*R*zoom n) b) w = 1 := by
  apply event_one k hp
  intro x hx
  exact lt_of_lt_of_le (not_le.mp heavy_ball) (measureReal_mono (bg.cover hw hx))

theorem tail (k : Small data) (hp : Range p) (fg : Measurable g)
    (bg : BoundedReading data k.limitSet g R) (ht : 0 < t) (lt : t < u) (hu : u < 1)
    (steps : GoodStep data (source k hp) g R t u M)
    (d : ℕ) (depth : N ≤ n+d) (step : n ≤ N) (nm : M ≤ n)
    (hw : Stop data n w) (bound : ν.real (tube data g w n R) ≤ exp (-b)) :
    event data (source k hp) (Fibre.test g ν (zoom N) a) w ≤ Budget.score N n M a b t := by
  induction d generalizing n w b with
  | zero => exact last_step k hp bg ht hw bound step (by omega)
  | succ d ih =>
    by_cases close : N ≤ n+M
    · exact last_step k hp bg ht hw bound step close
    obtain ⟨m,pos,cap,shr,rare⟩ := steps ν n nm w hw b bound
    let X := Budget.score N n M a b t
    have xp : 0 ≤ X := (Budget.score_pos _ _ _ _ _ _).le
    let Z := Fibre.test g ν (2*R*zoom (n+m)) (b+u*m)
    have start : zoom (n+m)/2 ≤ spanX data w :=
      (div_le_div_of_nonneg_right (zoom_mono (Nat.le_add_right n m)) (by norm_num)).trans hw.1
    have local_bound (v : Path) (ext : w <+: v) (hv : Stop data (n+m) v) :
        event data (source k hp) (Fibre.test g ν (zoom N) a) v ≤
          X * safe m M t u + X * extra m M * event data (source k hp) Z v := by
      have next_bound {b : ℝ} : ν.real (tube data g v (n+m) R) ≤ exp (-b) →
          event data (source k hp) (Fibre.test g ν (zoom N) a) v ≤ Budget.score N (n+m) M a b t :=
         ih (n := n+m) (w := v) (by omega) (by omega) (by omega) hv
      by_cases ok : ν.real (tube data g v (n+m) R) ≤ exp (-(b+u*m))
      · exact ((next_bound ok).trans (better cap ht lt hu)).trans
          (le_add_of_nonneg_right (mul_nonneg (mul_nonneg xp (extra_nonneg _ _))
            measureReal_nonneg))
      have old := (measureReal_mono (μ := ν) (BoundedReading.nest k bg hw ext shr)).trans bound
      have eq : event data (source k hp) Z v = 1 := charge k hp bg hv ok
      rw [eq,mul_one,← mul_add]
      exact (next_bound old).trans (worse cap ht lt hu)
    refine (event_compare k hp (test_m fg ν (zoom N) a)
      (test_m fg ν (2*R*zoom (n+m)) (b+u*m)) w (n+m) start _ _ local_bound).trans ?_
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left rare
      (mul_nonneg xp (extra_nonneg _ _)))).trans ?_
    rw [mul_assoc,← mul_add]
    exact (mul_le_mul_of_nonneg_left (spend lt) xp).trans_eq (mul_one _)

theorem zero_bias (k : Small data) (hp : Range p) (fg : Measurable g)
    (bg : BoundedReading data k.limitSet g R) (ht : 0 < t) (lt : t < u) (hu : u < 1)
    (steps : GoodStep data (source k hp) g R t u M) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (depth : M ≤ N) :
    (source k hp).real (Fibre.test g ν (zoom N) a) ≤ Budget.score N M M a 0 t := by
  let S := Fibre.test g ν (zoom N) a
  let X := Budget.score N M M a 0 t
  let P := fun w => event data (source k hp) S w ≤ X
  have root (w : Path) (hw : Stop data M w) : P w := by
    exact tail k hp fg bg ht lt hu steps N (by omega) depth le_rfl hw
      (by rw [neg_zero,exp_zero]; exact measureReal_le_one)
  have split (w) (l : P (w++[false])) (r : P (w++[true])) : P w := by
    have ms : MeasurableSet S := test_m fg _ _ _
    unfold P at *
    rw [event_split k hp ms]
    linarith only [mul_le_mul_of_nonneg_left l hp.left.le,
      mul_le_mul_of_nonneg_left r hp.1.le]
  exact start_stop k M P root split

end Critical.Cantor.Near
end
