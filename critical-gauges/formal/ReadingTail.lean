import ReadingStep

/-! This induction yields an exponential tail without any independence
between different stopping steps. All branching identities are with
respect to the source, so the real readings may overlap freely. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
namespace Critical.Cantor.Fibre
open Tree Quad Walk Critical.Fine Critical.Fine.Budget

variable {K : Set Point} {p : ℝ} {g : Point → ℝ} {R t u a b : ℝ}
  {n m M N : ℕ} {w : Path} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem last_step (k : Attractor K) (hp : Range p)
    (bg : BoundedReading K g R) (ht : 0 < t) (hw : Stop n w)
    (bound : ν.real (tube g w n R) ≤ exp (-b)) (step : n ≤ N) (close : N ≤ n+M) :
    event (source k hp) (test g ν (zoom N) a) w ≤ Budget.score N n M a b t := by
  by_cases h : b ≤ a
  · exact measureReal_le_one.trans (terminal close ht h)
  have empty : ∀ x ∈ K, word w x ∉ test g ν (zoom N) a := by
    intro x hx
    have c := (measureReal_mono (μ := ν) (bg.enclose hw step hx)).trans bound
    exact not_lt.mpr (c.trans (exp_le_exp.mpr (neg_le_neg (le_of_not_ge h))))
  rw [event_empty k hp empty]
  exact (Budget.score_pos _ _ _ _ _ _).le

theorem charge (k : Attractor K) (hp : Range p)
    (bg : BoundedReading K g R) (hw : Stop n w)
    (heavy_ball : ¬ ν.real (tube g w n R) ≤ exp (-b)) :
    event (source k hp) (test g ν (2*R*zoom n) b) w = 1 := by
  apply event_one k hp
  intro x hx
  exact lt_of_lt_of_le (not_le.mp heavy_ball) (measureReal_mono (bg.cover hw hx))

theorem tail (k : Attractor K) (hp : Range p) (fg : Measurable g)
    (bg : BoundedReading K g R) (ht : 0 < t) (lt : t < u) (hu : u < 1)
    (steps : GoodStep (source k hp) g R t u M)
    (d : ℕ) (depth : N ≤ n+d) (step : n ≤ N) (nm : M ≤ n)
    (hw : Stop n w) (bound : ν.real (tube g w n R) ≤ exp (-b)) :
    event (source k hp) (test g ν (zoom N) a) w ≤ Budget.score N n M a b t := by
  induction d generalizing n w b with
  | zero => exact last_step k hp bg ht hw bound step (by omega)
  | succ d ih =>
    by_cases close : N ≤ n+M
    · exact last_step k hp bg ht hw bound step close
    obtain ⟨m,pos,cap,shr,rare⟩ := steps ν n nm w hw b bound
    let X := Budget.score N n M a b t
    have xp : 0 ≤ X := (Budget.score_pos _ _ _ _ _ _).le
    let Z := test g ν (2*R*zoom (n+m)) (b+u*m)
    have start : zoom (n+m)/2 ≤ size w :=
      (div_le_div_of_nonneg_right (zoom_mono (Nat.le_add_right n m)) (by norm_num)).trans hw.1
    have local_bound (v : Path) (ext : w <+: v) (hv : Stop (n+m) v) :
        event (source k hp) (test g ν (zoom N) a) v ≤
          X * safe m M t u + X * extra m M * event (source k hp) Z v := by
      have next_bound {b : ℝ} : ν.real (tube g v (n+m) R) ≤ exp (-b) →
          event (source k hp) (test g ν (zoom N) a) v ≤ Budget.score N (n+m) M a b t :=
         ih (n := n+m) (w := v) (by omega) (by omega) (by omega) hv
      by_cases ok : ν.real (tube g v (n+m) R) ≤ exp (-(b+u*m))
      · exact ((next_bound ok).trans (better cap ht lt hu)).trans
          (le_add_of_nonneg_right (mul_nonneg (mul_nonneg xp (extra_nonneg _ _))
            measureReal_nonneg))
      have old := (measureReal_mono (μ := ν) (bg.nest k hw ext shr)).trans bound
      have eq : event (source k hp) Z v = 1 := charge k hp bg hv ok
      rw [eq,mul_one,← mul_add]
      exact (next_bound old).trans (worse cap ht lt hu)
    refine (event_compare k hp (test_m fg ν (zoom N) a)
      (test_m fg ν (2*R*zoom (n+m)) (b+u*m)) w (n+m) start _ _ local_bound).trans ?_
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left rare
      (mul_nonneg xp (extra_nonneg _ _)))).trans ?_
    rw [mul_assoc,← mul_add]
    exact (mul_le_mul_of_nonneg_left (spend lt) xp).trans_eq (mul_one _)

theorem zero_bias (k : Attractor K) (hp : Range p) (fg : Measurable g)
    (bg : BoundedReading K g R) (ht : 0 < t) (lt : t < u) (hu : u < 1)
    (steps : GoodStep (source k hp) g R t u M) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (depth : M ≤ N) :
    (source k hp).real (test g ν (zoom N) a) ≤ Budget.score N M M a 0 t := by
  let S := test g ν (zoom N) a
  let X := Budget.score N M M a 0 t
  let P := fun w => event (source k hp) S w ≤ X
  have root (w : Path) (hw : Stop M w) : P w := by
    exact tail k hp fg bg ht lt hu steps N (by omega) depth le_rfl hw
      (by rw [neg_zero,exp_zero]; exact measureReal_le_one)
  have split (w) (l : P (w++[false])) (r : P (w++[true])) : P w := by
    have ms : MeasurableSet S := test_m fg _ _ _
    unfold P at *
    rw [event_split k hp ms]
    linarith only [mul_le_mul_of_nonneg_left l hp.left.le,
      mul_le_mul_of_nonneg_left r hp.1.le]
  exact start_stop M P root split

end Critical.Cantor.Fibre
end
