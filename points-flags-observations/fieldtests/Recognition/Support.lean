import Recognition.Words

/-! # Products of typical letters and their normalizations -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Classical BigOperators Topology ENNReal NNReal ProbabilityTheory
namespace Recognition
open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band
universe u

section Support

open Matrix Critical.Shuffle LocalTest.Masked.Atlas LocalTest.Masked.Infinity
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Type*} [MeasurableSpace A]
    {p : Measure A} {M : A → Square I} {s : Set A}

omit [DecidableEq I] in
lemma full_set (hm : AEMeasurable (flat ∘ M) p) (hs : ∀ᵐ a ∂p, a ∈ s) :
    essential p M ⊆ closure (M '' s) := by
  let C := {x : I × I → ℝ | unflat x ∈ closure (M '' s)}
  have hu : Continuous (unflat (I := I)) :=
    continuous_matrix (fun i j ↦ continuous_apply (i,j))
  have hc : IsClosed C := isClosed_closure.preimage hu
  have he : ∀ᵐ x ∂p.map (flat ∘ M), x ∈ C := by
    apply (ae_map_iff hm hc.measurableSet).mpr
    filter_upwards [hs] with a ha
    exact subset_closure (show M a ∈ M '' s from ⟨a,ha,rfl⟩)
  intro B hb
  exact Measure.support_subset_of_isClosed hc he hb

lemma close_product {S T : Set (Square I)} (hs : S ⊆ closure T)
    (w : List (Square I)) (hw : ∀ a ∈ w, a ∈ S) :
    w.prod ∈ closure (↑(Submonoid.closure T) : Set (Square I)) := by
  let K := Submonoid.closure T
  change w.prod ∈ K.topologicalClosure
  refine K.topologicalClosure.list_prod_mem ?_
  intro a ha
  exact closure_mono (show T ⊆ (↑K : Set (Square I)) from Submonoid.subset_closure)
    (hs (hw a ha))

lemma norm_cont {B : Square I} (hb : 0 < B.det) :
    ContinuousAt (fun X : Square I ↦ flat (Infinity.scale X • X)) B := by
  have hd : Continuous (fun X : Square I ↦ X.det) := continuous_id.matrix_det
  have hu : Continuous (fun X : Square I ↦ X.det ^ ((Fintype.card I:ℝ)⁻¹)) :=
    hd.rpow_const (fun _ ↦ Or.inr (by positivity))
  have h₀ : ContinuousAt (Infinity.scale (I := I)) B :=
    hu.continuousAt.inv₀ (Real.rpow_pos_of_pos hb _).ne'
  have hf : Continuous (flat (I := I)) := by
    apply continuous_pi
    intro i
    unfold flat
    fun_prop
  exact hf.continuousAt.comp (h₀.smul continuousAt_id)

end Support

section Polynomial

open Matrix Critical.Shuffle LocalTest.Masked.Atlas LocalTest.Masked.Infinity
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Type*} [MeasurableSpace A]
    {p : Measure A} {M : A → Square I} {s : Set A}

open MvPolynomial in
lemma polynomial_test {f : SLg I → ℝ} (hf : Regular Critical.Shuffle.entries f) :
    ∃ P : Infinity.Poly I, ∀ x : SLg I, eval (flat x.val) P = f x := by
  induction hf with
  | const a => exact ⟨C a,fun x ↦ eval_C a⟩
  | coord i => exact ⟨X i,fun x ↦ eval_X i⟩
  | add _ _ hf hg =>
    obtain ⟨P,hP⟩ := hf
    obtain ⟨Q,hQ⟩ := hg
    exact ⟨P+Q,fun x ↦ by rw [map_add,hP,hQ]⟩
  | mul _ _ hf hg =>
    obtain ⟨P,hP⟩ := hf
    obtain ⟨Q,hQ⟩ := hg
    exact ⟨P*Q,fun x ↦ by rw [map_mul,hP,hQ]⟩

def normalize [Nonempty I] (M : Square I) (hm : 0 < M.det) : SLg I :=
  ⟨Infinity.scale M • M,Infinity.determinant_one M hm⟩

theorem dense_test [Nonempty I] {T : Set (Square I)} (hd : DenseSL T)
    {S : Set (SLg I)}
    (h : ∀ u : Square I, u ∈ Submonoid.closure T → ∀ hu : 0 < u.det, normalize u hu ∈ S) :
    DenseIn Critical.Shuffle.entries S := by
  intro x f hf hv
  obtain ⟨P,hP⟩ := polynomial_test hf
  rw [← hP]
  refine hd P ?_ x.val x.property
  intro w hw hu
  have hm : w.prod ∈ Submonoid.closure T :=
    (Submonoid.closure T).list_prod_mem (fun a ha ↦ Submonoid.subset_closure (hw a ha))
  exact (hP (normalize w.prod hu)).trans (hv _ (h w.prod hm hu))

end Polynomial

section Dense

open Matrix Critical.Shuffle LocalTest.Masked.Atlas LocalTest.Masked.Infinity
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Type*} [MeasurableSpace A]
    {p : Measure A} {M : A → Square I} {s : Set A}

lemma dense_realized {S T : Set (Square I)} (hd : DenseSL S)
    (hs : S ⊆ closure T)
    {P : Infinity.Poly I}
    (hv : ∀ a : Square I, a ∈ Submonoid.closure T → 0 < a.det →
      MvPolynomial.eval (flat (Infinity.scale a • a)) P = 0) :
    ∀ B : Square I, B.det = 1 → MvPolynomial.eval (flat B) P = 0 := by
  apply hd P
  intro w hw hu
  have hm : w.prod ∈ closure (↑(Submonoid.closure T) : Set (Square I)) :=
    close_product hs w hw
  let f := fun X : Square I ↦ MvPolynomial.eval (flat (Infinity.scale X • X)) P
  have hc : ContinuousAt f w.prod :=
    (MvPolynomial.continuous_eval P).continuousAt.comp (norm_cont hu)
  have hdet : Continuous (fun X : Square I ↦ X.det) := continuous_id.matrix_det
  change f w.prod = 0
  by_contra hn
  have h₀ : {X : Square I | 0 < X.det} ∈ 𝓝 w.prod :=
    hdet.continuousAt (lt_mem_nhds hu)
  have h₁ : {X : Square I | f X ≠ 0} ∈ 𝓝 w.prod := hc (compl_singleton_mem_nhds hn)
  obtain ⟨a,⟨ha,hf⟩,ht⟩ := mem_closure_iff_nhds.mp hm _ (inter_mem h₀ h₁)
  exact hf (hv a ht ha)

lemma conull_dense (hd : DenseSL (essential p M))
    (hm : AEMeasurable (flat ∘ M) p) (hs : ∀ᵐ a ∂p, a ∈ s) : DenseSL (M '' s) := by
  intro P hv
  apply dense_realized hd (full_set hm hs)
  intro B hB
  have hw : ∃ w : List (Square I), (∀ a ∈ w, a ∈ M '' s) ∧ w.prod = B := by
    induction hB using Submonoid.closure_induction with
    | mem a ha => exact ⟨[a],by simpa,by simp⟩
    | one => exact ⟨[],by simp,by simp⟩
    | mul a b _ _ ia ib =>
      obtain ⟨u,hu,rfl⟩ := ia
      obtain ⟨w,hw,rfl⟩ := ib
      exact ⟨u++w,fun i hi ↦ (List.mem_append.mp hi).elim (hu i) (hw i),List.prod_append⟩
  obtain ⟨w,hw,rfl⟩ := hw
  exact hv w hw

end Dense

section Contraction

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action p μ z n} {S : Set A}

lemma supported_word (m : Paired.Action p μ z n)
    {w : Fin b → A} (hw : ∀ i, w i ∈ S) :
    (word m b).A w ∈ Submonoid.closure (m.A '' S) := by
  induction b with
  | zero => exact (Submonoid.closure (m.A '' S)).one_mem
  | succ b ih =>
    let x := separate A b w
    change m.A x.1 * (word m b).A x.2 ∈ _
    refine Submonoid.mul_mem _ (Submonoid.subset_closure ⟨x.1,hw 0,rfl⟩) (ih ?_)
    intro i
    exact hw (Fin.succAbove 0 i)

lemma contracting (hs : ∀ᵐ a ∂p, a ∈ S)
    (hn : (∫ w, Real.log ‖(word m b).A w‖ ∂Pullback.words p b) < 0) :
    ∃ T ∈ Submonoid.closure (m.A '' S), ‖T‖ < 1 ∧ ∃ U, T * U = 1 := by
  have ht : ∀ᵐ w ∂Pullback.words p b, ∀ i, w i ∈ S := by
    rw [← (front_law p b).map_eq]
    exact word_property hs b
  have hw : ∃ w : Fin b → A, (∀ i, w i ∈ S) ∧ ‖(word m b).A w‖ < 1 := by
    by_contra! h
    apply hn.not_ge
    apply integral_nonneg_of_ae
    filter_upwards [ht] with w he
    exact Real.log_nonneg (h w he)
  obtain ⟨w,hw,hu⟩ := hw
  refine ⟨_,supported_word m hw,hu,(word m b).B w,?_⟩
  ext x
  exact (word m b).left w x

end Contraction

section Determinant

open Matrix Critical.Shuffle LocalTest.Masked.Atlas LocalTest.Masked.Infinity
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Type*} [MeasurableSpace A]
    {p : Measure A} {M : A → Square I} {s : Set A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {e : Module.Basis I ℝ E} {T U : Endo E}

lemma unit_excluded [Nontrivial E] (ht : ‖T‖ < 1) :
    LinearMap.det T.toLinearMap ≠ 1 := by
  have hf : 0 < Module.finrank ℝ E := Module.finrank_pos
  have h : Tendsto (fun i : ℕ ↦ LinearMap.det (T^i).toLinearMap)
      atTop (𝓝 (LinearMap.det (0 : Endo E).toLinearMap)) :=
    ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht)
  rw [ContinuousLinearMap.coe_zero,LinearMap.det_zero,zero_pow hf.ne'] at h
  intro he
  have hl : Tendsto (fun i : ℕ ↦ LinearMap.det (T^i).toLinearMap) atTop (𝓝 1) := by
    simp_rw [ContinuousLinearMap.coe_pow,map_pow,he,one_pow]
    exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique h hl)

omit [FiniteDimensional ℝ E] in
lemma invertible_det (h : T * U = 1) : LinearMap.det T.toLinearMap ≠ 0 := by
  have ht : LinearMap.det T.toLinearMap * LinearMap.det U.toLinearMap = 1 := by
    rw [← map_mul,← ContinuousLinearMap.coe_mul,h,ContinuousLinearMap.coe_one,map_one]
  exact left_ne_zero_of_mul_eq_one ht

theorem square_det [Nontrivial E] (h : T * U = 1) (ht : ‖T‖ < 1) :
    0 < LinearMap.det (T*T).toLinearMap ∧ LinearMap.det (T*T).toLinearMap ≠ 1 := by
  have hm : ‖T*T‖ < 1 := (norm_mul_le ..).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) ht.le).trans_lt ht)
  refine ⟨?_,unit_excluded hm⟩
  rw [ContinuousLinearMap.coe_mul,map_mul,← sq]
  exact sq_pos_of_ne_zero (invertible_det h)

end Determinant

end Recognition
end
