import Paired.Tensor

/-! # Changing the coefficients of an affine field -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Endo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
abbrev Field (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × Endo E

def atPoint (F : Field E) (x : E) : E := F.1 + F.2 x

def pullField (A B : Endo E) (b : E) (F : Field E) : Field E :=
  (B (atPoint F b),B.comp (F.2.comp A))

lemma atPoint_norm (F : Field E) (x : E) : ‖atPoint F x‖ ≤ (1+‖x‖)*‖F‖ := by
  rw [atPoint,add_mul,one_mul,mul_comm ‖x‖]
  exact (norm_add_le _ _).trans (add_le_add (norm_fst_le F)
    ((F.2.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_snd_le F) (norm_nonneg _))))

lemma atPoint_pair (F : Field E) (x y : E) : ‖atPoint F x - atPoint F y‖ ≤ ‖F‖*‖x-y‖ := by
  rw [atPoint,atPoint,add_sub_add_left_eq_sub,← map_sub]
  exact (F.2.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_snd_le F) (norm_nonneg _))

lemma atPoint_pull (A B : Endo E) (b : E) (F : Field E) (x : E) :
    atPoint (pullField A B b F) x = B (atPoint F (A x+b)) := by
  simp [atPoint,pullField,add_comm (A x) b,add_assoc]

lemma pullField_norm (A B : Endo E) (b : E) (F : Field E) :
    ‖pullField A B b F‖ ≤ ‖B‖ * max (1+‖b‖) ‖A‖ * ‖F‖ := by
  rw [Prod.norm_def,mul_assoc]
  apply max_le
  · apply (B.le_opNorm _).trans
    exact mul_le_mul_of_nonneg_left ((atPoint_norm F b).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (norm_nonneg _)
  apply (B.opNorm_comp_le _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (F.2.opNorm_comp_le _).trans
  rw [mul_comm ‖F.2‖]
  exact mul_le_mul (le_max_right _ _) (norm_snd_le F) (norm_nonneg _)
    (le_max_of_le_right (norm_nonneg _))

lemma fields_ext {F G : Field E} (h : ∀ x, atPoint F x = atPoint G x) : F = G := by
  have h₁ : F.1 = G.1 := by simpa [atPoint] using h 0
  apply Prod.ext h₁
  apply ContinuousLinearMap.ext
  intro x
  exact add_left_cancel (show G.1 + F.2 x = G.1 + G.2 x by simpa only [atPoint,h₁] using h x)

lemma pullField_guard (A B : Endo E) (b : E) (h : ∀ x, A (B x) = x) (F : Field E) :
    ‖F‖ ≤ ‖A‖ * max (1+‖B b‖) ‖B‖ * ‖pullField A B b F‖ := by
  have he : pullField B A (-(B b)) (pullField A B b F) = F := by
    apply fields_ext
    intro x
    rw [atPoint_pull,atPoint_pull,h,map_add,map_neg,h,h,add_assoc,neg_add_cancel,add_zero]
  have hh := pullField_norm B A (-(B b)) (pullField A B b F)
  rwa [he,norm_neg] at hh

end Fields

section Incidence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def incidence (F : Field E) (x n : E) := |inner ℝ n (atPoint F x)|

lemma incidence_scale (F : Field E) (x n : E) (r : ℝ) :
    incidence (r • F) x n = |r| * incidence F x n := by
  have he : atPoint (r • F) x = r • atPoint F x := by simp [atPoint,smul_add]
  rw [incidence,he,real_inner_smul_right,abs_mul]
  rfl

lemma incidence_cont : Continuous
    (fun z : Field E × E × E ↦ incidence z.1 z.2.1 z.2.2) := by
  unfold incidence atPoint
  fun_prop

lemma incidence_change [FiniteDimensional ℝ E] (F : Field E) (A B : Endo E)
    (x b n m : E) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (h : ∃ u : ℝ, ContinuousLinearMap.adjoint B n = u • m) :
    incidence (pullField A B b F) x n ≤ ‖B‖ * incidence F (A x+b) m := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨u,hu⟩ := h
  have hv := (ContinuousLinearMap.adjoint B).le_opNorm n
  rw [hu,norm_smul,Real.norm_eq_abs,hm,hn,mul_one,mul_one,
    ContinuousLinearMap.adjoint.norm_map] at hv
  rw [incidence,atPoint_pull,← ContinuousLinearMap.adjoint_inner_left,hu,
    real_inner_smul_left,abs_mul,incidence]
  exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)

lemma incidence_center (F : Field E) (x y n : E) (hn : ‖n‖ = 1) (hf : ‖F‖ = 1) :
    incidence F x n - incidence F y n ≤ ‖x-y‖ := by
  apply (abs_sub_abs_le_abs_sub _ _).trans
  rw [← inner_sub_right]
  apply (abs_real_inner_le_norm _ _).trans
  rw [hn,one_mul]
  simpa only [hf,one_mul] using atPoint_pair F x y

def nearLine (n m : E) := min ‖n-m‖ ‖n+m‖

lemma incidence_direction (F : Field E) (y n m : E) (hf : ‖F‖ = 1) :
    incidence F y n - incidence F y m ≤ nearLine n m * (1+‖y‖) := by
  have hy : ‖atPoint F y‖ ≤ 1 + ‖y‖ := by simpa [hf] using atPoint_norm F y
  unfold incidence nearLine
  rw [min_mul_of_nonneg _ _ (by positivity)]
  apply le_min
  · apply (abs_sub_abs_le_abs_sub _ _).trans
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  · apply (abs_sub_abs_le_abs_add _ _).trans
    rw [← inner_add_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

lemma incidence_compare (F : Field E) (x y n m : E) (hm : ‖m‖ = 1) (hf : ‖F‖ = 1) :
    incidence F x n ≤ incidence F y m + (‖x-y‖ + nearLine n m*(1+‖x‖)) := by
  linarith [incidence_center F x y m hm hf,incidence_direction F x n m hf]

end Incidence

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def amount (A B : Endo E) (b : E) := 1 + ‖A‖ + ‖B‖ + ‖b‖

lemma amount_big (A B : Endo E) (b : E) : 1 ≤ amount A B b := by
  unfold amount
  linarith [norm_nonneg A,norm_nonneg B,norm_nonneg b]

lemma fourth_cost (A B : Endo E) (b : E) :
    ‖A‖ * max (1+‖B b‖) ‖B‖ * ‖B‖ ≤ amount A B b ^ 4 := by
  let H := amount A B b
  have hH : 1 ≤ H := amount_big _ _ _
  have hp := zero_le_one.trans hH
  have h₁ : ‖A‖ ≤ H := by
    unfold H amount
    linarith [norm_nonneg B,norm_nonneg b]
  have h₂ : ‖B‖ ≤ H := by
    unfold H amount
    linarith [norm_nonneg A,norm_nonneg b]
  have h₃ : 1+‖b‖ ≤ H := by
    unfold H amount
    linarith [norm_nonneg A,norm_nonneg B]
  have hh : max (1+‖B b‖) ‖B‖ ≤ H^2 := by
    rw [sq]
    refine max_le ?_ (h₂.trans (le_mul_of_one_le_right hp hH))
    calc
      _ ≤ H + H * ‖b‖ := add_le_add hH
        ((B.le_opNorm b).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg b)))
      _ = H * (1+‖b‖) := by ring
      _ ≤ H * H := mul_le_mul_of_nonneg_left h₃ hp
  calc
    _ ≤ H * H^2 * H := by
      gcongr
    _ = H^4 := by ring

lemma power_cost {W : Type*} [MeasurableSpace W] {p : Measure W} {D : W → ℝ}
    (hn : ∀ w, 1 ≤ D w) (hm : ∃ s : ℝ, 0 < s ∧ Integrable (fun w ↦ D w ^ s) p) :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun w ↦ (D w ^ 4) ^ t) p := by
  obtain ⟨s,hs,hi⟩ := hm
  refine ⟨s/4,by positivity,hi.congr (ae_of_all _ fun w ↦ ?_)⟩
  change D w ^ s = (D w ^ (4:ℕ)) ^ (s/4)
  rw [← Real.rpow_natCast_mul (zero_le_one.trans (hn w))]
  congr 1
  push_cast
  ring

end Bounds

section Coordinate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {X : Type*} [MeasurableSpace X] {W : Type u} [MeasurableSpace W]
    {p : Measure W} {μ : Measure X} {Y : X → ℝ} {a C c d L : ℝ}
    {z n : X → E} {b : Motion p μ Y a C}

def normalValue (z n : X → E) (u : Field E × X) := incidence u.1 (z u.2) (n u.2)

lemma normal_obs (hz : Measurable z) (hn : Measurable n) : Observation (normalValue z n) where
  meas := by
    letI := FiniteDimensional.proper ℝ E
    letI := FiniteDimensional.proper ℝ (Endo E)
    exact incidence_cont.measurable.comp
      (measurable_fst.prodMk ((hz.comp measurable_snd).prodMk (hn.comp measurable_snd)))
  nn _ _ := abs_nonneg _
  cont x := incidence_cont.comp (continuous_id.prodMk
    (continuous_const (y := (z x,n x))))
  scale r F x := incidence_scale F (z x) (n x) r

structure Affine (b : Motion p μ Y a C) (z n : X → E) where
  A : W → Endo E
  B : W → Endo E
  trans : W → E
  left : ∀ w y, A w (B w y) = y
  mA : Measurable A
  mB : Measurable B
  mt : Measurable trans
  point : ∀ w x, z (b.step (w,x)) = A w (z x)+trans w
  normal : ∀ w x, ∃ u : ℝ,
    ContinuousLinearMap.adjoint (B w) (n x) = u • n (b.step (w,x))
  moment : ∃ s : ℝ, 0 < s ∧
    Integrable (fun w ↦ amount (A w) (B w) (trans w) ^ s) p

def Affine.change (h : Affine b z n) (hu : ∀ x, ‖n x‖ = 1) :
    Change b (normalValue z n) where
  raw u := pullField (h.A u.2) (h.B u.2) (h.trans u.2) u.1
  meas := by
    letI := FiniteDimensional.proper ℝ E
    letI := FiniteDimensional.proper ℝ (Endo E)
    have hc : Continuous (fun y : (Endo E × Endo E) × E × Field E ↦
        pullField y.1.1 y.1.2 y.2.1 y.2.2) := by
      unfold pullField atPoint
      fun_prop
    exact hc.measurable.comp (((h.mA.comp measurable_snd).prodMk (h.mB.comp measurable_snd)).prodMk
      ((h.mt.comp measurable_snd).prodMk measurable_fst))
  invCost w := ‖h.A w‖ * max (1+‖h.B w (h.trans w)‖) ‖h.B w‖
  normCost w := ‖h.B w‖
  guard F w := pullField_guard _ _ _ (h.left w) F
  read F w x := by
    simp only [normalValue,h.point]
    exact incidence_change F _ _ _ _ _ _ (hu x) (hu _) (h.normal w x)
  size w := amount (h.A w) (h.B w) (h.trans w) ^ 4
  big w := one_le_pow₀ (amount_big _ _ _)
  upper w := fourth_cost _ _ _
  cost := (Measurable.add (Measurable.add (measurable_const.add h.mA.norm)
    h.mB.norm) h.mt.norm).pow_const (4:ℕ)
  moment := power_cost (fun w ↦ amount_big (h.A w) (h.B w) (h.trans w)) h.moment

end Coordinate

end Paired
end
