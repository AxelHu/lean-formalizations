import Paired.Blocks

/-! # One contraction inequality on the actual probability space -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Combine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}
    [FiniteDimensional ℝ E]
    {W : Type u} [MeasurableSpace W] {p : Measure W} {V : Type u} [MeasurableSpace V]
    {q : Measure V} [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure μ]

/-- The first part of the word acts on the outside. -/
def Action.join (m : Action p μ z n) (l : Action q μ z n) :
    Action (p.prod q) μ z n where
  step u := m.step (u.1.1,l.step (u.1.2,u.2))
  law := m.law.comp (((MeasurePreserving.id p).prod l.law).comp
    (measurePreserving_prodAssoc p q μ))
  A u := (m.A u.1).comp (l.A u.2)
  B u := (l.B u.2).comp (m.B u.1)
  trans u := m.A u.1 (l.trans u.2) + m.trans u.1
  left u y := by simp only [ContinuousLinearMap.comp_apply,l.left,m.left]
  point u x := by
    simp only [m.point,l.point,ContinuousLinearMap.comp_apply,map_add,add_assoc]
  normal u x := by
    letI := FiniteDimensional.complete ℝ E
    obtain ⟨d,hd⟩ := l.normal u.2 x
    obtain ⟨c,hc⟩ := m.normal u.1 (l.step (u.2,x))
    exact ⟨d*c,by rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,
      hd,map_smul,hc,smul_smul]⟩

omit [FiniteDimensional ℝ E] in
lemma joint_amount (A B C D : Endo E) (b d : E) :
    amount (A.comp C) (D.comp B) (A d+b) ≤ amount A B b * amount C D d := by
  let r := amount C D d
  have hr : 1 ≤ r := amount_big ..
  have h₁ : ‖C‖+‖d‖ ≤ r := by
    unfold r amount
    linarith [norm_nonneg D]
  have h₂ : ‖D‖ ≤ r := by
    unfold r amount
    linarith [norm_nonneg C,norm_nonneg d]
  calc
    _ ≤ 1 + ‖A‖*‖C‖ + ‖D‖*‖B‖ + (‖A‖*‖d‖+‖b‖) :=
      add_le_add (add_le_add (add_le_add le_rfl (A.opNorm_comp_le C))
        (D.opNorm_comp_le B)) ((norm_add_le ..).trans (add_le_add (A.le_opNorm d) le_rfl))
    _ = 1 + ‖A‖*(‖C‖+‖d‖) + ‖B‖*‖D‖ + ‖b‖ := by ring
    _ ≤ r + ‖A‖*r + ‖B‖*r + ‖b‖*r := by
      exact add_le_add (add_le_add (add_le_add hr
        (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))
        (le_mul_of_one_le_right (norm_nonneg _) hr)
    _ = _ := by change _ = (1+‖A‖+‖B‖+‖b‖)*r; ring

end Combine

section MatrixMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}
    [FiniteDimensional ℝ E]
    {W : Type u} [MeasurableSpace W] {p : Measure W} {V : Type u} [MeasurableSpace V]
    {q : Measure V} [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {m : Action p μ z n} {l : Action q μ z n} {s : ℝ}

lemma Coeff.join (hm : Coeff m s) (hl : Coeff l s) (hs : 0 < s) : Coeff (m.join l) s := by
  letI := FiniteDimensional.proper ℝ E
  letI := FiniteDimensional.proper ℝ (Endo E)
  have hc : Continuous (fun u : Endo E × Endo E ↦ u.1.comp u.2) := by fun_prop
  have ha : Measurable (m.join l).A :=
    hc.measurable.comp ((hm.mA.comp measurable_fst).prodMk (hl.mA.comp measurable_snd))
  have hb : Measurable (m.join l).B :=
    hc.measurable.comp ((hl.mB.comp measurable_snd).prodMk (hm.mB.comp measurable_fst))
  have ht : Measurable (m.join l).trans := by
    have he : Continuous (fun u : Endo E × E ↦ u.1 u.2) := by fun_prop
    exact (he.measurable.comp ((hm.mA.comp measurable_fst).prodMk
      (hl.mt.comp measurable_snd))).add (hm.mt.comp measurable_fst)
  have hh : Measurable (size (m.join l)) :=
    ((measurable_const.add ha.norm).add hb.norm).add ht.norm
  refine ⟨ha,hb,ht,(hm.moment.mul_prod hl.moment).mono_nonneg
    (hh.pow_const s).aestronglyMeasurable (ae_of_all _ fun _ ↦
      Real.rpow_nonneg (zero_le_one.trans (amount_big ..)) _) (ae_of_all _ fun u ↦ ?_)⟩
  dsimp only
  have hn (v : W) : 0 ≤ size m v := zero_le_one.trans (amount_big ..)
  have hk (v : V) : 0 ≤ size l v := zero_le_one.trans (amount_big ..)
  rw [← Real.mul_rpow (hn _) (hk _)]
  exact Real.rpow_le_rpow (zero_le_one.trans (amount_big ..)) (joint_amount ..) hs.le

lemma Coeff.submul (hm : Coeff m s) (hl : Coeff l s) (hs : 0 < s) :
    (∫ u, ‖(m.join l).A u‖^s ∂p.prod q) ≤ (∫ w, ‖m.A w‖^s ∂p) * (∫ v, ‖l.A v‖^s ∂q) := by
  rw [← integral_prod_mul]
  refine integral_mono ((hm.join hl hs).matrix hs)
    ((hm.matrix hs).mul_prod (hl.matrix hs)) (fun u ↦ ?_)
  dsimp only
  rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((m.A _).opNorm_comp_le _) hs.le

end MatrixMean

section Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}
    [FiniteDimensional ℝ E]
    {W : Type u} [MeasurableSpace W] {p : Measure W} {V : Type u} [MeasurableSpace V]
    {q : Measure V} [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure μ]
    {m : Action p μ z n} {l : Action q μ z n} {r t : ℝ}

/-- No triangle inequality is required. A small power of projective
distance, scaled to be at most one, is the intended cost. -/
structure Distance (n : X → E) where
  cost : X × X → ℝ
  meas : Measurable cost
  nn : ∀ u, 0 ≤ cost u
  bound : ∀ u, cost u ≤ 1
  controls : ∀ δ : ℝ, 0 < δ → ∃ d : ℝ, 0 < d ∧
    ∀ x y, δ < nearLine (n x) (n y) → d ≤ cost (x,y)

namespace Distance
variable {D : Distance n}

def contracts (D : Distance n) (m : Action p μ z n) (r : ℝ) :=
  ∀ x y, (∫ w, D.cost (m.step (w,x),m.step (w,y)) ∂p) ≤ r * D.cost (x,y)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma finite {I : Type*} [MeasurableSpace I] {f g : I → X} (D : Distance n)
    (R : Measure I) [IsFiniteMeasure R] (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun i ↦ D.cost (f i,g i)) R :=
  Integrable.of_bound (D.meas.comp (hf.prodMk hg)).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ (Real.norm_of_nonneg (D.nn _)).trans_le (D.bound _))

omit [IsProbabilityMeasure μ] in
lemma pair (D : Distance n) (m : Action p μ z n) (x y : X) :
    Integrable (fun w ↦ D.cost (m.step (w,x),m.step (w,y))) p :=
  D.finite p (m.law.measurable.comp (measurable_id.prodMk measurable_const))
    (m.law.measurable.comp (measurable_id.prodMk measurable_const))

lemma contracts.join (hm : D.contracts m r) (hl : D.contracts l t)
    (hr : 0 ≤ r) : D.contracts (m.join l) (r*t) := by
  intro x y
  have hi := D.pair (m.join l) x y
  rw [integral_prod_symm _ hi,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl x y) hr)
  rw [← integral_const_mul]
  exact integral_mono hi.integral_prod_right ((D.pair l x y).const_mul r)
    fun v ↦ hm (l.step (v,x)) (l.step (v,y))

end Distance

end Projective

section AverageTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}
    [FiniteDimensional ℝ E]
    {W : Type u} [MeasurableSpace W] {p : Measure W} {V : Type u} [MeasurableSpace V]
    {q : Measure V} [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure μ]
    {m : Action p μ z n} {l : Action q μ z n} {r t : ℝ}
    {D : Distance n}

theorem Distance.contracts.tail (hc : D.contracts m r) (hr : 0 ≤ r)
    {δ d ε : ℝ} (hd : 0 < d) (h : ∀ x y, δ < nearLine (n x) (n y) → d ≤ D.cost (x,y))
    (ht : r ≤ d*ε) (x : X) :
    (p.prod μ).real (discrepancy m δ x) ≤ ε := by
  let f := fun u : W × X ↦ D.cost (m.step u,m.step (u.1,x))
  have hi : Integrable f (p.prod μ) :=
    D.finite _ m.law.measurable (m.law.measurable.comp (measurable_fst.prodMk measurable_const))
  have he : (∫ u, f u ∂p.prod μ) ≤ r := by
    rw [integral_prod_symm _ hi]
    apply le_trans (integral_mono hi.integral_prod_right (integrable_const r) ?_)
    · simp
    exact fun y ↦ (hc y x).trans (mul_le_of_le_one_right hr (D.bound _))
  have nn : ∀ᵐ u ∂p.prod μ, 0 ≤ f u := ae_of_all _ fun _ ↦ D.nn _
  have hb := mul_meas_ge_le_integral_of_nonneg nn hi d
  apply le_trans _ (le_of_mul_le_mul_left (hb.trans (he.trans ht)) hd)
  exact measureReal_mono fun u hu ↦ show d ≤ f u from h _ _ hu

end AverageTail

section Repetition

/-- The word length is chosen after the two error tolerances.
Its sample space need not be fixed in advance. -/
structure BlockSpace where
  room : Type u
  measurable : MeasurableSpace room
  law : @Measure room measurable
  prob : @IsProbabilityMeasure room measurable law

attribute [instance] BlockSpace.measurable BlockSpace.prob

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}
    [FiniteDimensional ℝ E]
    {W : Type u} [MeasurableSpace W] {p : Measure W} {V : Type u} [MeasurableSpace V]
    {q : Measure V} [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {m : Action p μ z n} {l : Action q μ z n} {s : ℝ} {D : Distance n} {r : ℝ}

theorem repeats (hm : Coeff m s) (hs : 0 < s) (hr : 0 ≤ r)
    (ha : (∫ w, ‖m.A w‖^s ∂p) ≤ r) (hn : D.contracts m r) (k : ℕ) :
    ∃ S : BlockSpace.{u}, ∃ l : Action S.law μ z n, Coeff l s ∧
      (∫ v, ‖l.A v‖^s ∂S.law) ≤ r^(k+1) ∧ D.contracts l (r^(k+1)) := by
  induction k with
  | zero =>
    simp only [zero_add,pow_one]
    exact ⟨⟨W,_,p,inferInstance⟩,m,hm,ha,hn⟩
  | succ k ih =>
    obtain ⟨S,g,hg,h₁,h₂⟩ := ih
    rw [pow_succ' r (k+1)]
    refine ⟨⟨W × S.room,_,p.prod S.law,inferInstance⟩,m.join g,
      hm.join hg hs,?_,hn.join h₂ hr⟩
    exact (hm.submul hg hs).trans (mul_le_mul ha h₁
      (integral_nonneg (fun v ↦ Real.rpow_nonneg (norm_nonneg _) _)) hr)

end Repetition

section Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {z n : X → E}
    [FiniteDimensional ℝ E]
    {W : Type u} [MeasurableSpace W] {p : Measure W} {V : Type u} [MeasurableSpace V]
    {q : Measure V} [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {m : Action p μ z n} {l : Action q μ z n} {s : ℝ}
    {D : Distance n} {r : ℝ}

theorem sync_of_one_block (hm : Coeff m s) (hs : 0 < s) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : (∫ w, ‖m.A w‖^s ∂p) ≤ r) (hn : D.contracts m r) :
    Sync (W := fun S : BlockSpace.{u} ↦ S.room) BlockSpace.law μ z n s := by
  intro δ ε hd he
  obtain ⟨d,hp,hc⟩ := D.controls δ hd
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (show 0 < min ε (d*ε) by positivity))).exists
  change r^(k+1) < min ε (d*ε) at hk
  obtain ⟨S,g,hg,h₁,h₂⟩ := repeats hm hs hr ha hn k
  exact ⟨S,g,hg,h₁.trans (hk.le.trans (min_le_left ..)),
    h₂.tail (pow_nonneg hr _) hp hc (hk.le.trans (min_le_right ..))⟩

variable [Nontrivial E]

omit [IsProbabilityMeasure q] in
/-- The single-letter action supplies qualitative spanning. The contraction
test can use any other stationary block, for instance a long deterministic power. -/
theorem one_block {J : Type*} [Fintype J] [DecidableEq J] {e : Module.Basis J ℝ E}
    (base : Action q μ z n) (hf : full e q base.A)
    (hnf : ∀ c, ¬∀ᵐ w ∂q, base.A w c+base.trans w = c)
    (hz : Measurable z) (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hm : Coeff m s) (hs : 0 < s) (hs' : s ≤ 1) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : (∫ w, ‖m.A w‖^s ∂p) ≤ r) (hD : D.contracts m r) :
    incidences μ z n :=
  normal_fields base hf hnf hz hn hu hs hs' (sync_of_one_block hm hs hr hr' ha hD)

end Single

end Paired
end
