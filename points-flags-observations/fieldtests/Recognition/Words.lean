import Recognition.Grid
import Displacement.Endpoint

/-! # From three blocks to the original iid experiment -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Classical BigOperators Topology ENNReal NNReal ProbabilityTheory
namespace Recognition
open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band
universe u

section Unroll

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}

def unroll (A : Type u) [MeasurableSpace A] (b : ℕ) :
    (k : ℕ) → (Fin k → Fin b → A) ≃ᵐ (Fin (b*k) → A)
  | 0 => {
    toFun := fun _ ↦ Fin.elim0
    invFun := fun _ ↦ Fin.elim0
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ funext (fun i ↦ Fin.elim0 i)
    measurable_toFun := measurable_const
    measurable_invFun := measurable_const }
  | k+1 => (separate (Fin b → A) k).trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (unroll A b k)).trans
        (splice A (b*k) b))

lemma unroll_law (p : Measure A) [IsProbabilityMeasure p] (b k : ℕ) :
    MeasurePreserving (unroll A b k) (Pullback.words (Pullback.words p b) k)
      (Pullback.words p (b*k)) := by
  induction k with
  | zero =>
    refine ⟨(unroll A b 0).measurable,?_⟩
    letI : IsProbabilityMeasure
        ((Pullback.words (Pullback.words p b) 0).map (unroll A b 0)) :=
      Measure.isProbabilityMeasure_map (unroll A b 0).measurable.aemeasurable
    ext s _
    rcases s.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · rw [he,measure_empty,measure_empty]
    have hu : s = univ := eq_univ_of_forall fun y ↦ (show x = y from funext (fun i ↦ Fin.elim0 i)) ▸ hx
    rw [hu,measure_univ,measure_univ]
  | succ k ih =>
    exact (splice_law p (b*k) b).comp (((MeasurePreserving.id _).prod ih).comp
      (splitLaw (Pullback.words p b) k))

end Unroll

section Composition

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E ≃L[ℝ] Block d} [MulAction G (Block d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action (Pullback.words p b) μ z n}

lemma position_tail (L : A → G) (u : Fin (k+1) → A) :
    position L u = L (separate A k u).1 * position L (separate A k u).2 := by
  rw [position_step]
  have hf : (separate A k u).2 = (fun i ↦ u i.succ) := by
    funext i
    change u (Fin.succAbove 0 i) = _
    rw [Fin.zero_succAbove]
  rw [hf]
  rfl

lemma position_splice (L : A → G) (u : Fin k → A) (v : Fin j → A) :
    position L (splice A j k (u,v)) = position L u * position L v := by
  induction k with
  | zero =>
    have hh : position L u = 1 := by simp [position]
    rw [hh,one_mul]
    rfl
  | succ k ih =>
    rw [position_tail (k := j+k) L (splice A j (k+1) (u,v)),splice_head j k u v,position_tail L u]
    exact (congrArg (L (separate A k u).1 * ·) (ih (separate A k u).2)).trans
      (mul_assoc ..).symm

def Realizes (φ : E ≃L[ℝ] Block d) (L : A → G)
    (m : Paired.Action (Pullback.words p b) μ z n) :=
  ∀ a x, φ (act m a x) = position L a • φ x

theorem Realizes.blocks (h : Realizes φ L m) (u : Fin k → Fin b → A) (x : E) :
    φ (act (word m k) u x) = position L (unroll A b k u) • φ x := by
  induction k with
  | zero =>
    have he : position L (unroll A b 0 u) = 1 := by change position (n := 0) L _ = 1; simp [position]
    rw [he,one_smul]
    change φ (x+0) = _
    rw [add_zero]
  | succ k ih =>
    let a := separate (Fin b → A) k u
    change φ (act (m.join (word m k)) (a.1,a.2) x) =
      position L (splice A (b*k) b (a.1,unroll A b k a.2)) • φ x
    rw [act_join,h _ _,ih,position_splice,mul_smul]

end Composition

section Product

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}

theorem front_law (p : Measure A) [IsProbabilityMeasure p] (k : ℕ) :
    MeasurePreserving (takeWord k) (iid p) (Pullback.words p k) := by
  induction k with
  | zero =>
    refine ⟨measurable_takeWord _,?_⟩
    haveI : IsProbabilityMeasure ((iid p).map (takeWord 0)) :=
      Measure.isProbabilityMeasure_map (measurable_takeWord _).aemeasurable
    ext s _
    rcases s.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · rw [he,measure_empty,measure_empty]
    have hu : s = univ := eq_univ_of_forall fun y ↦ (Subsingleton.elim x y) ▸ hx
    rw [hu,measure_univ,measure_univ]
  | succ k ih =>
    have hf := ((splitLaw p k).symm (separate A k)).comp ((MeasurePreserving.id p).prod ih)
    refine ⟨measurable_takeWord _,?_⟩
    rw [← iid_prepend p,Measure.map_map (measurable_takeWord _) measurable_prepend]
    refine Eq.trans ?_ hf.map_eq
    apply Measure.map_congr
    exact ae_of_all _ fun w ↦ ((separate A k).symm_apply_eq.mpr
      (split_at_succ k w.1 w.2).symm).symm

theorem joint_law (p : Measure A) [IsProbabilityMeasure p] (k : ℕ) :
    MeasurePreserving (fun w ↦ (takeWord k w,tailSeq k w)) (iid p)
      ((Pullback.words p k).prod (iid p)) := by
  obtain ⟨P,hP,he⟩ := split_iid p k
  refine ⟨(measurable_takeWord _).prodMk (measurable_tailSeq _),?_⟩
  have h := congrArg Measure.fst he
  change ((iid p).map _).map Prod.fst = _ at h
  rw [Measure.map_map measurable_fst ((measurable_takeWord k).prodMk (measurable_tailSeq k)),
      Measure.fst_prod] at h
  change (iid p).map (takeWord k) = P at h
  rw [(front_law p k).map_eq] at h
  rwa [h]

end Product

section Rows

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable [MeasurableSpace G] [MeasurableMul₂ G]
    {Y : Type*} [MeasurableSpace Y] [MulAction G Y] [MeasurableSMul₂ G Y]
    {v : (ℕ → A) → Y} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : Ω → Y}

def visibleAt (L : A → G) (R : G) (z : Ω → Y) (k : ℕ) (w : (Fin k → A) × Ω) :=
  (w.1,R • position L w.1 • z w.2)

theorem visibleAt_m (hL : Measurable L) (hz : Measurable z) (R : G) (k : ℕ) :
    Measurable (visibleAt L R z k) :=
  measurable_fst.prodMk (measurable_const.smul
    (((measurable_position hL k).comp measurable_fst).smul (hz.comp measurable_snd)))

theorem row_map (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) (R : G) (k : ℕ) :
    MeasurePreserving (visibleAt L R v k) ((Pullback.words p k).prod (iid p))
      (LocalTest.Masked.row p G hv k R) := by
  have hm := visibleAt_m hL hv R k
  refine ⟨hm,?_⟩
  rw [LocalTest.Masked.row,law_apply]
  have hr := (joint_law p k).map_eq
  rw [← hr,Measure.map_map hm (joint_law p k).measurable]
  apply Measure.map_congr
  filter_upwards [equivariant_word he k] with w hw
  change (takeWord k w,R • position L (takeWord k w) • v (tailSeq k w)) = (takeWord k w,R • v w)
  rw [← hw]

theorem same_row [IsProbabilityMeasure μ] (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hz : MeasurePreserving z μ ((iid p).map v)) (R : G) (k : ℕ) :
    MeasurePreserving (visibleAt L R z k) ((Pullback.words p k).prod μ) (LocalTest.Masked.row p G hv k R) := by
  have hv' : MeasurePreserving v (iid p) ((iid p).map v) := ⟨hv,rfl⟩
  let F := visibleAt L R (id : Y → Y) k
  have hf : Measurable F := visibleAt_m hL measurable_id R k
  have h₀ : MeasurePreserving F ((Pullback.words p k).prod ((iid p).map v)) (LocalTest.Masked.row p G hv k R) := by
    refine ⟨hf,?_⟩
    have h := (MeasurePreserving.id (Pullback.words p k)).prod hv'
    rw [← h.map_eq,Measure.map_map hf h.measurable]
    exact (row_map hL hv he R k).map_eq
  exact h₀.comp ((MeasurePreserving.id (Pullback.words p k)).prod hz)

end Rows

section Triple

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E ≃L[ℝ] Block d} [MulAction G (Block d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action (Pullback.words p b) μ z n}
    {l : ℕ} {F : Paired.Field E} {Δ X Y B D r a : ℝ} {P R : G}
    {v : (ℕ → A) → Block d}

abbrev Segment (A : Type u) (b k : ℕ) := Fin k → Fin b → A

abbrev segmentLaw (p : Measure A) [IsProbabilityMeasure p] (b k : ℕ) :=
  Pullback.words (Pullback.words p b) k

def gather (A : Type u) [MeasurableSpace A] (b k j l : ℕ) :
    (Segment A b k × Segment A b j × Segment A b l) ≃ᵐ (Fin (b*(l+j+k)) → A) :=
  (Displacement.collect (Fin b → A) k j l).trans (unroll A b (l+j+k))

theorem gather_law (p : Measure A) [IsProbabilityMeasure p] (b k j l : ℕ) :
    MeasurePreserving (gather A b k j l)
      ((segmentLaw p b k).prod ((segmentLaw p b j).prod (segmentLaw p b l)))
      (Pullback.words p (b*(l+j+k))) :=
  (unroll_law p b (l+j+k)).comp (Displacement.collect_law (Pullback.words p b) k j l)

theorem Realizes.three (h : Realizes φ L m) (u : Segment A b k)
    (w : Segment A b j) (t : Segment A b l) (x : E) :
    φ (act ((word m k).join ((word m j).join (word m l))) (u,w,t) x) =
    position L (gather A b k j l (u,w,t)) • φ x := by
  rw [← Displacement.collect_act]
  exact h.blocks _ x

theorem Realizes.perturb (h : Realizes φ L m)
    (hf : ∀ y : E, φ (y + Δ • atPoint F y) = P⁻¹ • R • φ y)
    (u : Segment A b k) (w : Segment A b j) (t : Segment A b l) (x : Ω) :
    let C := position L (gather A b k j l (u,w,t))
    C⁻¹ • P⁻¹ • R • C • φ (z x) =
      φ (Displacement.endTrial (word m k) (word m j) (word m l) F Δ u w t x) := by
  let C := position L (gather A b k j l (u,w,t))
  let a := (word m k).join ((word m j).join (word m l))
  let s := (u,w,t)
  let y := act a s (z x)
  change C⁻¹ • P⁻¹ • R • C • φ (z x) = φ (trial a s F Δ (z x))
  rw [inv_smul_eq_iff]
  have hh : C • φ (z x) = φ y := (h.three u w t _).symm
  rw [hh,← hf]
  change _ = position L (gather A b k j l (u,w,t)) • _
  rw [← h.three u w t]
  apply congrArg φ
  change y + Δ • atPoint F y = a.A s (a.B s (y + Δ • atPoint F y - a.trans s)) + a.trans s
  rw [a.left,sub_add_cancel]

end Triple

section Letters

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

def Letter (φ : E ≃L[ℝ] Block d) (L : A → G) (m : Paired.Action p μ z n) :=
  ∀ a x, φ (act m a x) = L a • φ x

lemma Letter.realizes (h : Letter φ L m) (b : ℕ) : Realizes φ L (word m b) := by
  induction b with
  | zero =>
    intro u x
    have he : position L u = 1 := by simp [position]
    rw [he,one_smul]
    change φ (x+0) = _
    rw [add_zero]
  | succ k ih =>
    intro u x
    change φ (act (m.join (word m k)) ((separate A k u).1,(separate A k u).2) x) = _
    rw [act_join,h _ _,ih _ _,position_tail,mul_smul]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] in
lemma Letter.no_centre (h : Letter φ L m) (hn : ∀ x : Block d, ¬∀ᵐ a ∂p, L a • x = x) :
    ∀ u, ¬∀ᵐ a ∂p, m.A a u + m.trans a = u := by
  intro u hu
  apply hn (φ u)
  filter_upwards [hu] with a ha
  rw [← h a u]
  exact congrArg φ ha

end Letters

end Recognition
end
