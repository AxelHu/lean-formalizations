import Recognition.Support
import Recognition.Gap

/-! # From support density to the full-set criterion -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Classical BigOperators Topology ENNReal NNReal ProbabilityTheory
namespace Recognition
open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band
universe u

section Convert

open Matrix Critical.Shuffle LocalTest.Masked.Atlas LocalTest.Masked.Infinity
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Type*} [MeasurableSpace A]
    {p : Measure A} {M : A → Square I} {s : Set A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {e : Module.Basis I ℝ E} {T U : Endo E}

def asOp (e : Module.Basis I ℝ E) (B : Square I) : Endo E :=
  (Matrix.toLin e e B).toContinuousLinearMap

lemma asOp_mul (e : Module.Basis I ℝ E) (B C : Square I) :
    asOp e (B*C) = asOp e B * asOp e C := by
  ext x
  exact Matrix.toLin_mul_apply e e e B C x

lemma asOp_one (e : Module.Basis I ℝ E) :
    asOp e 1 = 1 := by
  ext x
  change Matrix.toLin e e 1 x = x
  rw [Matrix.toLin_one,LinearMap.id_apply]

lemma asOp_matrix (e : Module.Basis I ℝ E) (T : Endo E) :
    asOp e (LinearMap.toMatrix e e T.toLinearMap) = T := by
  ext x
  exact LinearMap.congr_fun (Matrix.toLin_toMatrix e e T.toLinearMap) x

theorem with_scale [Nonempty I] (e : Module.Basis I ℝ E) (B : Square I)
    (h : 0 < B.det) : ∃ a : ℝ, scaled e (normalize B h) a = asOp e B ∧
      (B.det ≠ 1 → a ≠ 0) := by
  let t := B.det ^ ((Fintype.card I : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos h _
  refine ⟨Real.log t,?_,?_⟩
  · ext x
    rw [scaled_apply,Real.exp_log ht]
    change t • Matrix.toLin e e (t⁻¹ • B) x = Matrix.toLin e e B x
    rw [map_smul,LinearMap.smul_apply,smul_inv_smul₀ ht.ne']
  intro hn ha
  have he : t = 1 := by rw [← Real.exp_log ht,ha,Real.exp_zero]
  have hu : t ^ Fintype.card I = B.det := Real.rpow_inv_natCast_pow h.le Fintype.card_ne_zero
  exact hn (hu.symm.trans (by rw [he,one_pow]))

end Convert

section Actual

open Matrix Critical.Shuffle LocalTest.Masked.Atlas LocalTest.Masked.Infinity
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Type*} [MeasurableSpace A]
    {p : Measure A} {M : A → Square I} {s : Set A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {e : Module.Basis I ℝ E} {T U : Endo E}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action p μ z n} [IsProbabilityMeasure p] {b : ℕ}

omit [MeasurableSpace A] in
lemma realized {f : A → Endo E} (h : ∀ a, asOp e (M a) = f a)
    {B : Square I} (hb : B ∈ Submonoid.closure (M '' s)) :
    asOp e B ∈ Submonoid.closure (f '' s) := by
  induction hb using Submonoid.closure_induction with
  | mem u hu =>
    obtain ⟨a,ha,rfl⟩ := hu
    rw [h]
    exact Submonoid.subset_closure ⟨a,ha,rfl⟩
  | one => rw [asOp_one]; exact Submonoid.one_mem _
  | mul u v _ _ hu hv =>
    rw [asOp_mul]
    exact Submonoid.mul_mem _ hu hv

theorem full_of_support [Nonempty I] [Nontrivial E]
    (h : ∀ a, asOp e (M a) = m.A a)
    (hm : AEMeasurable (flat ∘ M) p) (hd : DenseSL (essential p M))
    (hn : (∫ w, Real.log ‖(word m b).A w‖ ∂Pullback.words p b) < 0) : full e p m.A := by
  intro s hs
  constructor
  · refine dense_test (conull_dense hd hm hs) ?_
    intro B hb hd'
    obtain ⟨a,ha,_⟩ := with_scale e B hd'
    refine ⟨a,?_⟩
    rw [ha]
    exact realized h hb
  obtain ⟨T,hT,ht,U,hu⟩ := contracting hs hn
  let B := LinearMap.toMatrix e e (T*T).toLinearMap
  have he : B.det = LinearMap.det (T*T).toLinearMap := LinearMap.det_toMatrix e _
  obtain ⟨hp,hp'⟩ := square_det hu ht
  have hp₀ : 0 < B.det := hp.trans_eq he.symm
  obtain ⟨a,ha,ha'⟩ := with_scale e B hp₀
  refine ⟨normalize B hp₀,a,ha' (he.trans_ne hp'),?_⟩
  rw [ha,show asOp e B = T*T from asOp_matrix ..]
  exact Submonoid.mul_mem _ hT hT

end Actual

section Identify

open Matrix
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E ≃L[ℝ] Block d} [MulAction G (Block d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action p μ z n}
    {l : ℕ} {F : Paired.Field E} {Δ X Y B D r a : ℝ} {P R : G}
    {v : (ℕ → A) → Block d}

    {g : G → Atlas.Basis (Fin (d+1))}

def frameBasis (φ : E ≃L[ℝ] Block d) : Module.Basis (Fin d) ℝ E :=
  (Pi.basisFun ℝ (Fin d)).map φ.symm.toLinearEquiv

omit [FiniteDimensional ℝ E] in
lemma frame_repr (φ : E ≃L[ℝ] Block d) (x : E) (i : Fin d) :
    (frameBasis φ).repr x i = φ x i := by
  rw [frameBasis,Module.Basis.map_repr]
  exact Pi.basisFun_repr ℝ (Fin d) (φ x) i

omit [FiniteDimensional ℝ E] in
lemma frame_at (φ : E ≃L[ℝ] Block d) (i : Fin d) :
    φ (frameBasis φ i) = Pi.single i 1 := by
  rw [frameBasis,Module.Basis.map_apply,Pi.basisFun_apply]
  exact φ.apply_symm_apply _

omit [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
lemma Letter.linear (h : Letter φ L m)
    (ha : ∀ P x, (g P).val *ᵥ Infinity.point x = Infinity.point (P • x)) (a : A) (x : E) :
    φ (m.A a x) = Infinity.linear (g (L a)).val *ᵥ φ x := by
  have ht := h a 0
  rw [act,map_zero,zero_add,map_zero] at ht
  have hx := h a x
  rw [act,map_add,ht,Infinity.affine_action (ha (L a)) (φ x),add_comm] at hx
  exact add_left_cancel hx

omit [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
theorem Letter.operator (h : Letter φ L m)
    (ha : ∀ P x, (g P).val *ᵥ Infinity.point x = Infinity.point (P • x)) (a : A) :
    asOp (frameBasis φ) (Infinity.linear (g (L a)).val) = m.A a := by
  have he : LinearMap.toMatrix (frameBasis φ) (frameBasis φ) (m.A a).toLinearMap =
      Infinity.linear (g (L a)).val := by
    ext i j
    rw [LinearMap.toMatrix_apply,frame_repr]
    change φ (m.A a (frameBasis φ j)) i = _
    rw [h.linear ha,frame_at,Matrix.mulVec_single_one]
    rfl
  rw [← he,asOp_matrix]

end Identify

section SupportTest

open Matrix
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E ≃L[ℝ] Block d} [MulAction G (Block d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action p μ z n}
    {l : ℕ} {F : Paired.Field E} {Δ X Y B D r a : ℝ} {P R : G}
    {v : (ℕ → A) → Block d}
variable [MeasurableSpace G] [MeasurableInv G] [MeasurableMul₂ G]
    [MeasurableSMul₂ G (Block d)] {R₀ : ℕ} {f : Segment A b l → Fin R₀}
    {U : Set (Fin R₀ × Block d)}
    {g : G → Atlas.Basis (Fin (d+1))}

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {ν : Measure E} [IsProbabilityMeasure ν] {s τ θ : ℝ}
    [Nontrivial E] [NeZero d] {e : Module.Basis (Fin d) ℝ E}
variable [Nonempty A] [StandardBorelSpace A]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {mark : A → M} {J κ : A → ℝ} {u : ℝ}

theorem at_support (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (ha : ∀ P x, (g P).val *ᵥ Infinity.point x = Infinity.point (P • x))
    (hnf : ∀ x : Block d, ¬∀ᵐ a ∂p, L a • x = x)
    (hφ : Short φ) (hz : MeasurePreserving (φ ∘ z) μ ((iid p).map v))
    (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hl : Letter φ L m)
    (hmat : AEMeasurable (fun a ↦ Atlas.flat (Infinity.linear (g (L a)).val)) p)
    (hdense : Infinity.DenseSL (Infinity.essential p (fun a ↦ Infinity.linear (g (L a)).val)))
    (hd : 1 < d) (hm : Coeff m s) (hs : 0 < s) (hb : BlockTest m b)
    (hν : Invariant m ν) (hr : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → Ratios ν ((2:ℝ)^τ) 2)
    (ht : Measurable mark) (hi : 0 ≤ u)
    (hi' : excess (iid p) (marks mark) first v = ENNReal.ofReal u)
    (hJ : Measurable J) (hk : Measurable κ)
    (hJ' : Integrable J p) (hk' : Integrable κ p)
    (h : ∀ᵐ a ∂p, Backward d (L a) (J a) (κ a))
    (hgap : u < ∫ a, J a ∂p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℝ, 0 < τ → τ ≤ ε → UniformTest g p hv τ := by
  have hf := full_of_support (M := fun a ↦ Infinity.linear (g (L a)).val)
    (e := frameBasis φ) (m := m) (hl.operator ha) hmat hdense hb.forward
  exact strict hL hv he ha hnf hφ hz hn hu hl hf hd hm hs hb hν hr
    ht hi hi' hJ hk hJ' hk' h hgap

end SupportTest

end Recognition
end
