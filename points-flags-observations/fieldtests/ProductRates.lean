import WordRates
import Mathlib.MeasureTheory.Group.Arithmetic

/-! ### DecoderSplit -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A S : Type*} [MeasurableSpace A] [MeasurableSpace S]

def tailSeq (n : ℕ) (w : ℕ → A) (i : ℕ) := w (i+n)

@[fun_prop] lemma measurable_tailSeq (n : ℕ) :
    Measurable (tailSeq (A := A) n) :=
  measurable_pi_lambda _ fun i ↦ measurable_pi_apply (i+n)

lemma split_at_succ (n : ℕ) (a : A) (w : ℕ → A) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ A) 0
      (takeWord (n+1) (prepend a w)) = (a, takeWord n w) := by
  apply Prod.ext
  · rfl
  · funext j
    change prepend a w (Fin.succAbove (0 : Fin (n+1)) j).val = w j.val
    rw [Fin.succAbove_zero, Fin.val_succ]
    rfl

variable (p : Measure A) [IsProbabilityMeasure p]

/-- Cut the actual infinite product into an independent word and tail. -/
theorem split_iid (n : ℕ) :
    ∃ P : Measure (Fin n → A), IsProbabilityMeasure P ∧
      (iid p).map (fun w ↦ (takeWord n w, tailSeq n w)) = P.prod (iid p) := by
  induction n with
  | zero =>
    let o : Fin 0 → A := Fin.elim0
    refine ⟨Measure.dirac o, inferInstance, ?_⟩
    rw [Measure.dirac_prod]
    apply Measure.map_congr
    exact ae_of_all _ fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih =>
    obtain ⟨P, hP, he⟩ := ih
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ A) 0
    let L := fun q : A × (ℕ → A) ↦ prepend q.1 q.2
    have hL : Measurable L := measurable_prepend
    have hP' : IsProbabilityMeasure ((p.prod P).map e.symm) :=
      Measure.isProbabilityMeasure_map e.symm.measurable.aemeasurable
    refine ⟨(p.prod P).map e.symm, hP', ?_⟩
    have h1 := Measure.map_prod_map (p.prod P) (iid p) e.symm.measurable measurable_id
    rw [Measure.map_id] at h1
    have h2 := Measure.map_prod_map p (iid p) measurable_id
      ((measurable_takeWord n).prodMk (measurable_tailSeq n))
    rw [Measure.map_id, he] at h2
    have h3 : (p.prod P).prod (iid p) =
        (p.prod (P.prod (iid p))).map MeasurableEquiv.prodAssoc.symm := by
      rw [← Measure.prodAssoc_prod, Measure.map_map
        MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable]
      simp
    rw [h1, h3, h2, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    conv_lhs => rw [← iid_prepend p, Measure.map_map (by fun_prop) hL]
    apply Measure.map_congr
    refine ae_of_all _ fun q ↦ Prod.ext ?_ rfl
    exact (e.symm_apply_eq.mpr (split_at_succ n q.1 q.2).symm).symm

end FlagRecovery.Decoder
end

/-! ### DecoderSplitSeed -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A S : Type*} [MeasurableSpace A] [MeasurableSpace S]

theorem split_seed (ν : Measure S) [IsProbabilityMeasure ν]
    (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    ∃ P : Measure (Fin n → A), IsProbabilityMeasure P ∧
      (ν.prod (iid p)).map (fun x ↦ (takeWord n x.2, (x.1, tailSeq n x.2))) =
        P.prod (ν.prod (iid p)) := by
  obtain ⟨P, hP, he⟩ := split_iid p n
  refine ⟨P, hP, ?_⟩
  let F := fun q : S × ((Fin n → A) × (ℕ → A)) ↦ (q.2.1, q.1, q.2.2)
  have hF : Measurable F := by unfold F; fun_prop
  have h1 := Measure.map_prod_map ν (iid p) measurable_id
    ((measurable_takeWord n).prodMk (measurable_tailSeq n))
  rw [Measure.map_id, he] at h1
  have h2 := Measure.map_prod_map (ν.prod P) (iid p) measurable_swap measurable_id
  rw [Measure.map_id, Measure.prod_swap] at h2
  trans (ν.prod (P.prod (iid p))).map F
  · rw [h1, Measure.map_map hF (by fun_prop)]
    rfl
  · rw [← Measure.prodAssoc_prod, ← Measure.prodAssoc_prod (μ := P) (ν := ν), h2,
      Measure.map_map hF MeasurableEquiv.prodAssoc.measurable,
      Measure.map_map MeasurableEquiv.prodAssoc.measurable (by fun_prop)]
    rfl

variable {M : Type*} [MeasurableSpace M] {m : A → M}

def glueMarks (m : A → M) (n : ℕ) (q : (Fin n → A) × S × (ℕ → M)) :
    S × (ℕ → M) :=
  (q.2.1, fun i ↦ if h : i < n then m (q.1 ⟨i,h⟩) else q.2.2 (i - n))

def laterMarks (n : ℕ) (q : S × (ℕ → M)) := (q.1, tailSeq n q.2)

theorem measurable_glue (hm : Measurable m) (n : ℕ) :
    Measurable (glueMarks (S := S) m n) := by
  refine (measurable_fst.comp measurable_snd).prodMk (measurable_pi_lambda _ ?_)
  intro i
  by_cases h : i < n
  · simp only [dif_pos h]
    exact hm.comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [dif_neg h]
    exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

theorem measurable_later (n : ℕ) :
    Measurable (laterMarks (M := M) (S := S) n) :=
  measurable_fst.prodMk ((measurable_tailSeq n).comp measurable_snd)

omit [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace S] in
theorem later_glue (m : A → M) (n : ℕ) (x : Fin n → A) (y : S × (ℕ → M)) :
    laterMarks n (glueMarks m n (x, y)) = y := by
  apply Prod.ext
  · rfl
  funext i
  simp [laterMarks, glueMarks, tailSeq]

omit [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace S] in
theorem glue_actual (m : A → M) (n : ℕ) (x : S × (ℕ → A)) :
    glueMarks m n (takeWord n x.2, marked m (x.1, tailSeq n x.2)) = marked m x := by
  apply Prod.ext
  · rfl
  funext i
  by_cases h : i < n
  · simp [glueMarks, takeWord, marked, h]
  · simp [glueMarks, marked, h, tailSeq, Nat.sub_add_cancel (Nat.le_of_not_lt h)]

end FlagRecovery.Decoder
end

/-! ### DecoderProduct -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A S M Y W : Type*}
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace M]
    [MeasurableSpace Y] [MeasurableSpace W]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace S] [Nonempty S]
    [StandardBorelSpace M] [Nonempty M] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace W] [Nonempty W]
    {p : Measure A} [IsProbabilityMeasure p] {ν : Measure S} [IsProbabilityMeasure ν]
    {R F : S × A → S} {m : A → M} {v : S × (ℕ → A) → Y} {b : Y → S × (ℕ → M)}

/-- The exact product can identify many distinct words. It loses no conditional
information if the boundary observation can be computed from the product, the
initial seed, the marks and the unused tail. -/
theorem product_information (hv : Measurable v) (hm : Measurable m) (hb : Measurable b)
    (base : ∀ᵐ x ∂ν.prod (iid p), b (v x) = marked m x)
    {n : ℕ} {k : (Fin n → A) → W} (hk : Measurable k)
    {H : ((S × (ℕ → M)) × W) × (S × (ℕ → A)) → Y} (hH : Measurable H)
    (he : ∀ᵐ x ∂ν.prod (iid p),
      H ((marked m x, k (takeWord n x.2)), (x.1, tailSeq n x.2)) = v x) :
    relative (ν.prod (iid p)) v (fun x ↦ takeWord n x.2) hb =
      relative (ν.prod (iid p)) v (fun x ↦ k (takeWord n x.2)) hb := by
  obtain ⟨P, hP, hi⟩ := split_seed ν p n
  have hw : Measurable (fun x : S × (ℕ → A) ↦ takeWord n x.2) :=
    (measurable_takeWord n).comp measurable_snd
  have hu : Measurable (fun x : S × (ℕ → A) ↦ (x.1, tailSeq n x.2)) :=
    measurable_fst.prodMk ((measurable_tailSeq n).comp measurable_snd)
  refine statistic_of_tail hw hu hi (measurable_marked hm)
    (measurable_glue hm n) (measurable_later n) (later_glue m n) hv hb ?_ hk hH ?_
  · filter_upwards [base] with x hx
    exact (glue_actual m n x).trans hx.symm
  · filter_upwards [base, he] with x hx hx'
    simp only [hx]
    exact hx'

/-- Both equalities in the marked word formula. The base may contain a continuous
mark sequence. All logarithms are natural and either side can be infinite. -/
theorem Chart.exact (D : Chart ν p R v) (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (hF : Measurable F) (hinv : ∀ᵐ x ∂ν.prod (iid p), F (R (x.1, letter x), letter x) = x.1)
    (hm : Measurable m) (hb : Measurable b)
    (base : ∀ᵐ x ∂ν.prod (iid p), b (v x) = marked m x)
    {n : ℕ} {k : (Fin n → A) → W} (hk : Measurable k)
    {H : ((S × (ℕ → M)) × W) × (S × (ℕ → A)) → Y} (hH : Measurable H)
    (he : ∀ᵐ x ∂ν.prod (iid p),
      H ((marked m x, k (takeWord n x.2)), (x.1, tailSeq n x.2)) = v x) :
    relative (ν.prod (iid p)) v (fun x ↦ k (takeWord n x.2)) hb =
      n • relative (ν.prod (iid p)) v letter hb := by
  have E := (markedChart hR hm hF hinv).copy hR hs (hb.comp D.observable) base
  rw [← product_information D.observable hm hb base hk hH he]
  exact D.prefix_info hb E hR hs n

end FlagRecovery.Decoder
end

/-! ### DecoderAction -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A G D : Type*} [Monoid G] {n : ℕ}

/-- Products are taken with the earliest letter on the left. -/
def position (L : A → G) (x : Fin n → A) := (List.ofFn (fun j ↦ L (x j))).prod

theorem position_step (L : A → G) (x : Fin (n+1) → A) :
    position L x = L (x 0) * position L (fun j : Fin n ↦ x j.succ) := by
  simp only [position, List.ofFn_succ, List.prod_cons]

variable [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]

theorem measurable_position [MeasurableSpace G] [MeasurableMul₂ G]
    {L : A → G} (hL : Measurable L) (n : ℕ) :
    Measurable (position L (n := n)) := by
  induction n with
  | zero =>
    have eq : position L (n := 0) = fun _ ↦ 1 := by
      funext x
      simp [position]
    rw [eq]
    exact measurable_const
  | succ n ih =>
    have eq : position L (n := n+1) =
        fun x ↦ L (x 0) * position L (fun j : Fin n ↦ x j.succ) := funext (position_step L)
    rw [eq]
    exact (hL.comp (measurable_pi_apply _)).mul
      (ih.comp (measurable_pi_lambda _ fun j ↦ measurable_pi_apply j.succ))

theorem tail_stationary (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    (iid p).map (tailSeq n) = iid p := by
  obtain ⟨P, hP, he⟩ := split_iid p n
  have h := congrArg Measure.snd he
  change ((iid p).map _).map Prod.snd = _ at h
  rw [Measure.map_map measurable_snd ((measurable_takeWord n).prodMk (measurable_tailSeq n)),
    Measure.snd_prod] at h
  exact h

/-- Iterate only the one-letter identity on the actual infinite product space. -/
theorem equivariant_word [MulAction G D] {L : A → G} {Q : (ℕ → A) → D}
    (he : ∀ᵐ w ∂iid p, Q w = L (w 0) • Q (tailSeq 1 w)) (n : ℕ) :
    ∀ᵐ w ∂iid p, Q w = position L (takeWord n w) • Q (tailSeq n w) := by
  induction n with
  | zero =>
    refine ae_of_all _ fun w ↦ ?_
    simp [position]
    rfl
  | succ n ih =>
    have hm : ∀ᵐ w ∂(iid p).map (tailSeq 1),
        Q w = position L (takeWord n w) • Q (tailSeq n w) := by
      rw [tail_stationary]
      exact ih
    filter_upwards [he, ae_of_ae_map (measurable_tailSeq 1).aemeasurable hm] with w hw ht
    rw [hw, ht, position_step, mul_smul]
    rfl

end FlagRecovery.Decoder
end

/-! ### DecoderPosition -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A S M Y G Z : Type*}
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace M]
    [MeasurableSpace Y] [MeasurableSpace G] [MeasurableSpace Z]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace S] [Nonempty S]
    [StandardBorelSpace M] [Nonempty M] [StandardBorelSpace Y] [Nonempty Y]
    [Monoid G] [StandardBorelSpace G] [MeasurableMul₂ G]
    [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {ν : Measure S} [IsProbabilityMeasure ν]
    {R F : S × A → S} {m : A → M} {v : S × (ℕ → A) → Y} {b : Y → S × (ℕ → M)}

/-- Exact products in a measurable monoid acting on a coding space. No separation
of the words as monoid elements, and no entropy assumption on the marks. -/
theorem Chart.position_info (D : Chart ν p R v) (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (hF : Measurable F) (hinv : ∀ᵐ x ∂ν.prod (iid p), F (R (x.1, letter x), letter x) = x.1)
    (hm : Measurable m) (hb : Measurable b)
    (base : ∀ᵐ x ∂ν.prod (iid p), b (v x) = marked m x)
    {L : A → G} (hL : Measurable L) {Q : (ℕ → A) → Z} (hQ : Measurable Q)
    (hq : ∀ᵐ w ∂iid p, Q w = L (w 0) • Q (tailSeq 1 w))
    {read : (S × (ℕ → M)) × Z → Y} (hr : Measurable read)
    (he : ∀ᵐ x ∂ν.prod (iid p), read (marked m x, Q x.2) = v x)
    (n : ℕ) :
    relative (ν.prod (iid p)) v (fun x ↦ position L (takeWord n x.2)) hb =
      n • relative (ν.prod (iid p)) v letter hb := by
  let H := fun q : ((S × (ℕ → M)) × G) × (S × (ℕ → A)) ↦
    read (q.1.1, q.1.2 • Q q.2.2)
  have hH : Measurable H := by unfold H; fun_prop
  refine D.exact hR hs hF hinv hm hb base (measurable_position hL n) hH ?_
  have h := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := iid p)).ae
    (equivariant_word hq n)
  filter_upwards [he, h] with x hx hx'
  exact (congrArg (fun z ↦ read (marked m x, z)) hx'.symm).trans hx

end FlagRecovery.Decoder
end
