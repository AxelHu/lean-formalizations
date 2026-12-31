import CutRecovery.Words

/-! # Read the frame and remove the independent reference -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.CutRecovery


section Sequences

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
    {b : Ω → B} {F : Ω → Frame n}

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace B] [Nonempty B]

variable {C W V : ℕ → Type*} [∀ a, MeasurableSpace (C a)] [∀ a, MeasurableSpace (W a)]
    [∀ a, MeasurableSpace (V a)] [∀ a, StandardBorelSpace (C a)]
    [∀ a, StandardBorelSpace (W a)] [∀ a, Nonempty (W a)]
    [∀ a, StandardBorelSpace (V a)]

/-- One family may be used for each cut and resolution. The auxiliary
alphabet may depend on the length and need not be countable. -/
def Experiments (C W V : ℕ → Type*) [∀ a, MeasurableSpace (C a)]
    [∀ a, MeasurableSpace (W a)] [∀ a, MeasurableSpace (V a)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → B) (F : Ω → Frame n) : Prop :=
  ∀ k h : Fin n, k.val + 1 = h.val → ∀ δ : ℝ, 0 < δ →
    ∃ (P : ∀ a, Stage n Ω B (C a) (W a) (V a)) (ρ L J R : ℕ → ℝ),
      (∀ᶠ a in atTop, (P a).Regular μ b F k h δ (ρ a) (L a) (J a) (R a)) ∧
      Tendsto (fun a ↦ μ.real (P a).goodᶜ) atTop (𝓝 0) ∧
      Tendsto (fun a ↦ J a - L a) atTop atTop ∧
      Tendsto (fun a ↦ R a / (J a - L a)) atTop (𝓝 0)

theorem Experiments.angles (A : Experiments C W V μ b F)
    (hb : Measurable b) (hf : BorelFrame F) : AngleTests μ hb F := by
  intro k h hk hv i j he δ hd
  obtain ⟨P,ρ,L,J,R,hreg,hgood,hgap,hprice⟩ := A k h hk δ hd
  obtain ⟨Z⟩ := hv.reader
  refine noGap_of_rate (T := fun a ↦ (P a).strip hb hf Z k i j)
    (ε := fun a ↦ (P a).S.width n) (m := fun a ↦ (P a).S.a) (ρ := ρ)
    hb ?_ ?_ hgap hprice
  · filter_upwards [hreg] with a ha
    exact (P a).bounds hb hf Z hk he hd ha
  simpa only [Stage.discard] using hgood

/-- A single interior graph of the pointed flag determines a measurable
basis. This direction of implication does not need a closure argument. -/
theorem Experiments.frame (A : Experiments C W V μ b F)
    (hb : Measurable b) (hf : BorelFrame F) (H : ∀ᵐ x ∂μ, Lower (F x))
    {t : ℕ} (ht : 0 < t) (ht' : t < n) (hv : Visible μ b F t) :
    ∃ R : B → Frame n, BorelFrame R ∧ ∀ᵐ x ∂μ, F x = R (b x) :=
  from_one_cut hf H (A.angles hb hf) ht ht' hv

end Sequences

section ChangeFrame

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
    {b : Ω → B} {F : Ω → Frame n}

theorem inverse_upper (H : Upper U.val) : Upper U.inv := by
  letI := U.invertible
  have h : BlockTriangular U.val id := H
  have a := blockTriangular_inv_of_blockTriangular h
  rw [Matrix.inv_eq_left_inv U.inv_val] at a
  exact a

/-- For a linear map between two points of the base, change both frames.
No invertibility of the middle matrix is needed here. -/
theorem adapt {G R V : Frame n} {A : Square (Fin n)}
    (h1 : Upper (R.inv * U.val)) (h2 : Upper (V.inv * G.val))
    (hm : Upper (U.inv * A * G.val)) :
    Upper (R.inv * A * V.val) := by
  have h : Upper (G.inv * V.val) := inverse_upper (U := V⁻¹ * G) h2
  have e := (h1.mul hm).mul h
  simp only [Matrix.mul_assoc] at e ⊢
  rw [← Matrix.mul_assoc G.val G.inv,G.val_inv,Matrix.one_mul,
    ← Matrix.mul_assoc U.val U.inv,U.val_inv,Matrix.one_mul] at e
  exact e

variable {D : Ω → Square (Fin n)} {T : Ω → Ω}

lemma change_basis (ht : MeasurePreserving T μ μ)
    {F R : Ω → Frame n} (he : ∀ᵐ x ∂μ, Upper ((R x).inv * (F x).val))
    (hs : ∀ᵐ x ∂μ, Upper ((F x).inv * D x * (F (T x)).val)) :
    ∀ᵐ x ∂μ, Upper ((R x).inv * D x * (R (T x)).val) := by
  have hu : ∀ᵐ x ∂μ.map T, Upper ((R x).inv * (F x).val) := by rwa [ht.map_eq]
  filter_upwards [he,ae_of_ae_map ht.measurable.aemeasurable hu,hs] with x hx hy hz
  exact adapt hx hy hz

lemma left_frame (G : Frame n) (hF : BorelFrame F) : BorelFrame fun x ↦ G * F x := by
  intro i j
  simp only [Units.val_mul,Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun a _ ↦ (hF a j).const_mul _

end ChangeFrame

section Freeze

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {Ω Y Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : Ω → Y} {F : Ξ × Ω → Frame n} {G : Ω → Frame n}
    {J : Ξ → Frame n} {D : Ω → Square (Fin n)} {T : Ω → Ω}

def observation (X : Ω → Y) (p : Ξ × Ω) := (p.1,X p.2)

lemma observed (hx : Measurable X) : Measurable (observation (Ξ := Ξ) X) :=
  measurable_fst.prodMk (hx.comp measurable_snd)

/-- The normalized frame in a fixed chart is a basis of the original
flag. It is not required to equal the original basis. -/
def SameFlag (ν : Measure Ξ) (μ : Measure Ω) (J : Ξ → Frame n)
    (F : Ξ × Ω → Frame n) (G : Ω → Frame n) :=
  ∀ᵐ p ∂ν.prod μ, Upper ((J p.1 * F p).inv * (G p.2).val)

theorem freeze {A : Ξ × Y → Frame n}
    (hA : BorelFrame A) (ha : ∀ᵐ p ∂ν.prod μ, F p = A (observation X p))
    (hg : SameFlag ν μ J F G) :
    ∃ R : Y → Frame n, BorelFrame R ∧ ∀ᵐ x ∂μ, Upper ((R (X x)).inv * (G x).val) := by
  obtain ⟨ξ,hξ⟩ := (Measure.ae_ae_of_ae_prod (ha.and hg)).exists
  refine ⟨fun y ↦ J ξ * A (ξ,y),left_frame (J ξ) ?_,?_⟩
  · intro i j
    exact (hA i j).comp (measurable_const.prodMk measurable_id)
  filter_upwards [hξ] with x hx
  have h := hx.2
  rw [hx.1] at h
  exact h

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [StandardBorelSpace Y] [Nonempty Y]
variable {C W V : ℕ → Type*} [∀ a, MeasurableSpace (C a)] [∀ a, MeasurableSpace (W a)]
    [∀ a, MeasurableSpace (V a)] [∀ a, StandardBorelSpace (C a)]
    [∀ a, StandardBorelSpace (W a)] [∀ a, Nonempty (W a)]
    [∀ a, StandardBorelSpace (V a)]

theorem point_frame (A : Experiments C W V (ν.prod μ) (observation X) F)
    (hx : Measurable X) (hf : BorelFrame F) (H : ∀ᵐ z ∂ν.prod μ, Lower (F z))
    {t : ℕ} (ht : 0 < t) (ht' : t < n) (hv : Visible (ν.prod μ) (observation X) F t)
    (hg : SameFlag ν μ J F G) (htm : MeasurePreserving T μ μ)
    (hs : ∀ᵐ x ∂μ, Upper ((G x).inv * D x * (G (T x)).val)) :
    ∃ R : Y → Frame n, BorelFrame R ∧
      ∀ᵐ x ∂μ, Upper ((R (X x)).inv * D x * (R (X (T x))).val) := by
  obtain ⟨B,hB,hb⟩ := A.frame (observed hx) hf H ht ht' hv
  obtain ⟨R,hR,hr⟩ := freeze hB hb hg
  exact ⟨R,hR,change_basis (R := R ∘ X) htm hr hs⟩

end Freeze

end LocalTest.Masked.CutRecovery
end
