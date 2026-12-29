import SpectralRows

/-! Assemble all the proper exterior powers and the determinant
on the same tape. The critical determinant exception is a one-step
identity in this model. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A] [Countable A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {d : ℕ} {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {π : W → Paths M A} {shift : W ≃ᵐ W} {past : Past W}

variable {a : ℕ → Paths M A → Fin d → ℝ} {l : Fin d → ℝ}
    {D : M × A → ℝ} {h : ℝ}

def sample (a : ℕ → Paths M A → Fin d → ℝ) (k : ℕ) (w : World M A) (n : ℕ) :=
  row (a n (path w)) k

def Rates (p : Measure (M × A)) [IsProbabilityMeasure p]
    (a : ℕ → Paths M A → Fin d → ℝ) (l : Fin d → ℝ) :=
  ∀ i, ∀ᵐ y ∂marked p, Tendsto (fun n : ℕ => a n y i / n) atTop (𝓝 (l i))

def Degree (p : Measure (M × A)) [IsProbabilityMeasure p]
    (a : ℕ → Paths M A → Fin d → ℝ) (l : Fin d → ℝ) (k : ℕ)
    (z : Lp ℝ 2 (Tape.Law p)) :=
  Tick Tape.past Tape.shift z ∧ Bounded Tape.shift (sample a k) (row l k) z

def Determinant (a : ℕ → Paths M A → Fin d → ℝ) (D : M × A → ℝ) :=
  ∀ y n, row (a n y) d = ∑ i ∈ Finset.range n, Real.log (D (pack y i))

abbrev Joint (p : Measure (M × A)) [IsProbabilityMeasure p]
    (a : ℕ → Paths M A → Fin d → ℝ) (l : Fin d → ℝ) (D : M × A → ℝ) (h : ℝ) :=
  Model p a l D h (Tape.Law p) path Tape.shift Tape.past

omit [Nonempty A] [StandardBorelSpace A] [Countable A] in
theorem Rates.sample (r : Rates p a l) (k : ℕ) :
    ∀ᵐ w ∂Tape.Law p, Tendsto (fun n => Spectral.sample a k w n / n) atTop (𝓝 (row l k)) :=
  ((path_law p).quasiMeasurePreserving.ae (ae_all_iff.mpr r)).mono fun _ e => row_rate e k

omit [Nonempty A] [StandardBorelSpace A] [Countable A] in
theorem Degree.of_bound (r : Rates p a l) {k : ℕ} {b : ℝ} {z : Lp ℝ 2 (Tape.Law p)}
    (t : Tick Tape.past Tape.shift z) (bound : Bounded Tape.shift (sample a k) b z) :
    Degree p a l k z := by
  rw [bound.mean (Tape.forward p) t (r.sample k)] at bound
  exact ⟨t,bound⟩

omit [Nonempty A] [StandardBorelSpace A] [Countable A] in
theorem Degree.start : Degree p a l 0 0 := by
  refine ⟨tick_zero _ _ _,?_⟩
  exact ae_of_all _ fun _ => ⟨0,fun n => by simp [sample,row_zero,addUp]⟩

omit [Nonempty A] [StandardBorelSpace A] [Countable A] in
theorem Degree.last (r : Rates p a l) (mD : Measurable D) (det : Determinant a D)
    (sq : MemLp (fun t => Real.log (D t)) 2 p) :
    ∃ z : Lp ℝ 2 (Tape.Law p), Degree p a l d z ∧
      (∫ t, Real.log (D t) ∂p) = ∑ i, l i ∧
      ∀ᵐ w ∂Tape.Law p, z w = Real.log (D (pack (path w) 0)) - ∑ i, l i := by
  let b := ∫ t, Real.log (D t) ∂p
  obtain ⟨z,t,eq⟩ := letter_tick mD.log sq (rfl : _ = b)
  have bound : Bounded Tape.shift (sample a d) b z := by
    filter_upwards [eq] with w hw
    refine ⟨0,fun n => ?_⟩
    simp only [sample,det _ _,addUp,hw,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,sub_self,abs_zero,le_refl]
  have mean := bound.mean (Tape.forward p) t (r.sample d)
  rw [row_last] at mean
  refine ⟨z,Degree.of_bound r t bound,mean,?_⟩
  rw [← mean]
  exact eq.mono fun _ hw => hw 0

theorem assemble (pos : 0 < d) (r : Rates p a l)
    (mD : Measurable D) (pD : ∀ᵐ t ∂p, 0 < D t) (det : Determinant a D)
    (sq : MemLp (fun t => Real.log (D t)) 2 p)
    (info : MemLp (surprise p) 2 p) (pay : (∫ t, surprise p t ∂p) = h)
    (proper : ∀ k, 0 < k → k < d → ∃ z, Degree p a l k z) :
    Nonempty (Joint p a l D h) := by
  obtain ⟨v,hv,_,trace⟩ := Degree.last r mD det sq
  obtain ⟨y,iy,eq⟩ := letter_tick surprise_measurable info pay
  let f := fun k : ℕ => if q : 0 < k ∧ k < d then (proper k q.1 q.2).choose
    else if k = 0 then 0 else v
  have z0 : f 0 = 0 := by simp [f]
  have zd : f d = v := by simp [f,pos.ne']
  have all : ∀ k ≤ d, Degree p a l k (f k) := by
    intro k hk
    rcases k.eq_zero_or_pos with e|e
    · rw [e,z0]
      exact Degree.start
    rcases lt_or_eq_of_le hk with lt|lt
    · rw [show f k = _ from dif_pos (And.intro e lt)]
      exact (proper k e lt).choose_spec
    rw [lt,zd]
    exact hv
  refine ⟨⟨path_law p,Tape.forward p,differences f d,y,tick_rows (fun k hk => (all k hk).1),
    iy,?_,?_,?_,pD,mD⟩⟩
  · exact bound_rows (x := fun w n => a n (path w)) (l := l) (Tape.shift_law p)
      (fun k hk => (all k hk).2)
  · exact eq.mono fun _ hw i => (hw i).symm
  rw [difference_trace,z0,sub_zero,zd]
  exact trace

end Critical.Selected.Spectral
end
