import ConditionalEntropy
import LossyObservations
import ResidualTests

/-! ### IncrementPrior -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

omit [Nonempty Y] [Nonempty A] in
/-- Replacing the true base predictor by any measurable kernel gives
an upper bound on the conditional information. -/
lemma upper_given (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    (K : Kernel Y A) [IsMarkovKernel K] :
    excess μ v a g ≤ given μ (fun x ↦ (v x,g x)) a (K.comap Prod.fst measurable_fst) := by
  have hm : MeasurableEmbedding (flipLast (Y := Y) (X := Z) (Z := A)) :=
    measurable_flipLast.measurableEmbedding (Function.LeftInverse.injective
      (show Function.LeftInverse flipLast flipLast from fun _ ↦ rfl))
  have eq : given μ (fun x ↦ (v x,g x)) a (K.comap Prod.fst measurable_fst) =
      refinedGiven μ v g a K := by
    unfold given refinedGiven
    rw [← embed_kl hm, Measure.map_map hm.measurable ((hv.prodMk hg).prodMk ha)]
    rfl
  rw [eq, excess_gap hg]
  exact le_add_left le_rfl

end FlagRecovery.Increments
end

/-! ### IncrementShift -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

variable {B X U : Type*} [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace U]
    [StandardBorelSpace B] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace U] [Nonempty U] {c : Ω → B} {d : Ω → X} {w : Ω → U}

variable [Nonempty B] {k : Ω → Z} {b : B → Y}

omit [Nonempty X] [Nonempty Y] [StandardBorelSpace Y] in
/-- A known first letter is harmless to a future innovation. Given the letter
and the finer future data, the new target can be formed deterministically.
Only the future base needs to be recoverable. -/
lemma shift_loses (D : Record μ (b ∘ c) T a)
    (hc : Measurable c) (hb : Measurable b) (hg : Measurable g)
    (hd : Measurable d) (hk : Measurable k) (hw : Measurable w)
    {Q : X → B} (hQ : Measurable Q)
    {F : (B × Z) × A → X × Z} (hF : Measurable F)
    (he : ∀ᵐ x ∂μ, F ((c (T x),g (T x)),a x) = (d x,k x))
    (hr : ∀ᵐ x ∂μ, Q (d x) = c (T x)) :
    excess μ d (w ∘ T) k ≤ excess μ c w g := by
  let K := posterior μ c w
  let L : Kernel (X × Z) U := (K.comap Q hQ).comap Prod.fst measurable_fst
  let V := fun x ↦ ((c (T x),g (T x)),a x)
  have hV : Measurable V := ((hc.prodMk hg).comp D.shift).prodMk D.letter
  refine (upper_given hd (hw.comp D.shift) hk (K.comap Q hQ)).trans ?_
  refine (drop_given hV (hw.comp D.shift) hF he L).trans_eq ?_
  have fresh := fresh_of_factor (hc.prodMk hg) (hb.comp measurable_fst) D
  have eq := fresh_given fresh (hc.prodMk hg) D.shift D.letter hw
    (K.comap Prod.fst measurable_fst)
  rw [← relative_excess hc hw hg]
  refine Eq.trans ?_ eq
  have hh : ∀ᵐ u ∂μ.map V, Q (F u).1 = u.1.1 := by
    rw [ae_map_iff hV.aemeasurable
      (measurable_relation (show Measurable (fun u ↦ Q (F u).1) from hQ.comp hF.fst) measurable_fst.fst)]
    filter_upwards [he,hr] with x hx hx'
    change Q (F ((c (T x),g (T x)),a x)).1 = c (T x)
    rw [hx]; exact hx'
  have eq' : μ.map V ⊗ₘ L.comap F hF =
      μ.map V ⊗ₘ (K.comap Prod.fst (measurable_fst (β := Z))).comap Prod.fst
        measurable_fst := by
    apply Measure.compProd_congr
    filter_upwards [hh] with u hu
    simp only [L, Kernel.comap_apply, hu]
  unfold given
  rw [eq']

end FlagRecovery.Increments
end

/-! ### IncrementWord -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

/-- The information in the next letter, after the preceding letters
have already been revealed. Defined without a subtraction. -/
def gain (μ : Measure Ω) [IsFiniteMeasure μ] (v : Ω → Y)
    (a : Ω → A) (T : Ω → Ω) (g : Ω → Z) (n : ℕ) :=
  excess μ (fun x ↦ (v x,(takeWord n ∘ tape T a) x)) (a ∘ T^[n]) g

def amount (μ : Measure Ω) [IsFiniteMeasure μ] (v : Ω → Y)
    (a : Ω → A) (T : Ω → Ω) (g : Ω → Z) (n : ℕ) :=
  excess μ v (takeWord n ∘ tape T a) g

lemma add_letter (D : Record μ v T a) (hg : Measurable g) (n : ℕ) :
    amount μ v a T g (n+1) = amount μ v a T g n + gain μ v a T g n := by
  let e : (Fin (n+1) → A) ≃ᵐ ((Fin n → A) × A) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ A) (Fin.last n)).trans
      MeasurableEquiv.prodComm
  have hW (j : ℕ) := (measurable_takeWord j).comp (measurable_tape D.shift D.letter)
  have split : e ∘ (takeWord (n+1) ∘ tape T a) =
      fun x ↦ ((takeWord n ∘ tape T a) x, (a ∘ T^[n]) x) := by
    funext x
    apply Prod.ext
    · funext i
      change tape T a x ((Fin.last n).succAbove i).val = tape T a x i.val
      rw [Fin.succAbove_last_apply]; rfl
    · rfl
  have hv := D.observable
  have ha := D.letter.comp (D.shift.iterate n)
  unfold amount gain
  rw [← relative_excess hv (hW (n+1)) hg,
    ← relative_embedding (hv.prodMk hg) (hW (n+1)) measurable_fst e.measurableEmbedding,
    split, relative_excess hv ((hW n).prodMk ha) hg, swap_cost hv ((hW n).prodMk ha) hg,
    chain_cost hv hg (hW n) ha, swap_cost hv hg (hW n), swap_cost (hv.prodMk (hW n)) hg ha]

end FlagRecovery.Increments
end

/-! ### IncrementDiminishes -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

variable {H : (Y × A) × Z → Z}

/-- Conditional information bought by a new letter decreases with
depth, even when the target loses information under its update. -/
theorem decreasing (D : Record μ v T a) (hg : Measurable g)
    (hH : Measurable H) (he : ∀ᵐ x ∂μ, H ((v (T x),a x),g (T x)) = g x) :
    Antitone (gain μ v a T g) := by
  apply antitone_nat_of_succ_le
  intro n
  let e : (Fin (n+1) → A) ≃ᵐ A × (Fin n → A) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ A) 0
  let U := fun j ↦ takeWord j ∘ tape T a
  let c := fun x ↦ (v x,U n x)
  let d := fun x ↦ (v x,U (n+1) x)
  have hU (j : ℕ) : Measurable (U j) :=
    (measurable_takeWord j).comp (measurable_tape D.shift D.letter)
  have split (x) : e (U (n+1) x) = (a x,U n (T x)) := by
    apply Prod.ext
    · rfl
    · funext i
      change a (T^[(Fin.succAbove (0 : Fin (n+1)) i).val] x) = a (T^[i.val] (T x))
      rw [Fin.succAbove_zero, Fin.val_succ, Function.iterate_succ_apply]
  let Q := fun t : Y × (Fin (n+1) → A) ↦
    (D.pull (t.1,(e t.2).1),(e t.2).2)
  let F := fun t : ((Y × (Fin n → A)) × Z) × A ↦
    ((D.push (t.1.1.1,t.2),e.symm (t.2,t.1.1.2)), H ((t.1.1.1,t.2),t.1.2))
  have hQ : Measurable Q := by have := D.map_pull; unfold Q; fun_prop
  have hF : Measurable F := by have := D.map_push; unfold F; fun_prop
  have hread : ∀ᵐ x ∂μ, Q (d x) = c (T x) := by
    filter_upwards [D.backward] with x hx
    simp only [Q, d, c, split x, ← hx]
  have hpush : ∀ᵐ x ∂μ, F ((c (T x),g (T x)),a x) = (d x,g x) := by
    filter_upwards [he,D.forward] with x hx hx'
    have hs := (e.symm_apply_eq.mpr (split x).symm)
    exact Prod.ext (Prod.ext hx'.symm hs) hx
  have h := shift_loses (b := Prod.fst) D (D.observable.prodMk (hU n))
    measurable_fst hg (D.observable.prodMk (hU (n+1))) hg (D.letter.comp (D.shift.iterate n))
    hQ hF hpush hread
  unfold gain
  rw [Function.iterate_succ]
  exact h

end FlagRecovery.Increments
end

/-! ### IncrementSum -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

omit [Nonempty Y] in
lemma initial (D : Record μ v T a) (hg : Measurable g) :
    amount μ v a T g 0 = 0 := by
  have hw := (measurable_takeWord 0).comp (measurable_tape D.shift D.letter)
  unfold amount
  rw [← relative_excess D.observable hw hg, relative_empty hw measurable_fst]

lemma gain_zero (D : Record μ v T a) (hg : Measurable g) :
    gain μ v a T g 0 = excess μ v a g := by
  let f : A → (Fin 1 → A) := fun x _ ↦ x
  have hf : MeasurableEmbedding f := by
    refine Measurable.measurableEmbedding (by unfold f; fun_prop) ?_
    exact Function.LeftInverse.injective (show Function.LeftInverse (fun u ↦ u 0) f from fun _ ↦ rfl)
  have hf' : takeWord 1 ∘ tape T a = f ∘ a := by
    funext x i
    have : i = 0 := Subsingleton.elim _ _
    rw [this]
    rfl
  have h := add_letter D hg 0
  rw [initial D hg,zero_add (gain μ v a T g 0)] at h
  rw [← h]
  unfold amount
  rw [hf', ← relative_excess D.observable (hf.measurable.comp D.letter) hg,
    relative_embedding (D.observable.prodMk hg) D.letter measurable_fst hf,
    relative_excess D.observable D.letter hg]

theorem gains (D : Record μ v T a) (hg : Measurable g) (n : ℕ) :
    amount μ v a T g n = ∑ j ∈ Finset.range n, gain μ v a T g j := by
  induction n with
  | zero => rw [initial D hg, Finset.range_zero, Finset.sum_empty]
  | succ n ih => rw [add_letter D hg, ih, Finset.sum_range_succ]

theorem concave (D : Record μ v T a) (hg : Measurable g)
    {H : (Y × A) × Z → Z} (hH : Measurable H)
    (he : ∀ᵐ x ∂μ, H ((v (T x),a x),g (T x)) = g x) (m n : ℕ) (h : m ≤ n) :
    amount μ v a T g (n+1) + amount μ v a T g m ≤
      amount μ v a T g n + amount μ v a T g (m+1) := by
  rw [add_letter D hg n, add_letter D hg m, add_assoc, add_comm (gain μ v a T g n)]
  exact add_le_add le_rfl (add_le_add le_rfl (decreasing D hg hH he h))

end FlagRecovery.Increments
end

/-! ### IncrementExact -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Barrier.Address

variable {S A M G Y Z : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace G]
    [Monoid G]
    [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {ν : Measure S} [IsProbabilityMeasure ν]
    {m : A → M} {L : A → G} {v : S × (ℕ → A) → Y} {b : Y → S × (ℕ → M)}
    {g : (ℕ → A) → Z} {read : (S × (ℕ → M)) × Z → Y}

variable {R : S × A → S}

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M]
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    [StandardBorelSpace G] [MeasurableMul₂ G]


/-- No inverse is used to identify the increments of product information.
In particular this also covers compositions of singular affine maps. -/
theorem monoid_gains (D : Chart ν p R v) (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (hm : Measurable m) (hb : Measurable b)
    (base : ∀ᵐ x ∂ν.prod (iid p), b (v x) = marked m x) (hL : Measurable L)
    (hg : Measurable g) (hq : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hr : Measurable read) (he : ∀ᵐ x ∂ν.prod (iid p), read (marked m x,g x.2) = v x)
    :
    ∃ t : ℕ → ℝ≥0∞, Antitone t ∧ t 0 = excess (ν.prod (iid p)) v letter (g ∘ Prod.snd) ∧
      ∀ n, excess (ν.prod (iid p)) v (fun x ↦ position L (takeWord n x.2)) (g ∘ Prod.snd) =
        ∑ j ∈ Finset.range n, t j := by
  let H := fun t : (Y × A) × Z ↦ L t.1.2 • t.2
  have hH : Measurable H := by unfold H; fun_prop
  have hg' : Measurable (g ∘ (Prod.snd : S × (ℕ → A) → _)) := hg.comp measurable_snd
  have ht : ∀ᵐ x ∂ν.prod (iid p),
      H ((v (walk R x),letter x), g (walk R x).2) = g x.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hq] with x hx
    exact hx.symm
  let E := D.record hR hs
  refine ⟨_,decreasing E hg' hH ht,gain_zero E hg',?_⟩
  intro n
  rw [← product_excess D.observable hm hb base hL hg hq hr he n, ← gains E hg' n]
  have hw : tape (walk R) letter = (Prod.snd : S × (ℕ → A) → ℕ → A) :=
    funext (tape_walk R)
  unfold amount
  rw [hw]
  rfl

/-- In the forward-only case a single positive word length is still
enough for exact recovery. There is no entropy finiteness hypothesis. -/
theorem monoid_test (D : Chart ν p R v) (hR : Measurable R) (hs : (ν.prod p).map R = ν)
    (hm : Measurable m) (hb : Measurable b)
    (base : ∀ᵐ x ∂ν.prod (iid p), b (v x) = marked m x) (hL : Measurable L)
    (hg : Measurable g) (hq : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hr : Measurable read) (he : ∀ᵐ x ∂ν.prod (iid p), read (marked m x,g x.2) = v x)
    {n : ℕ} (hn : n ≠ 0) :
    excess (ν.prod (iid p)) v (fun x ↦ position L (takeWord n x.2)) (g ∘ Prod.snd) = 0 ↔
    ∀ᵐ y ∂(ν.prod (iid p)).map v, ∃ z,
      posterior (ν.prod (iid p)) v (g ∘ Prod.snd) y = Measure.dirac z := by
  let H := fun t : (Y × A) × Z ↦ L t.1.2 • t.2
  have hH : Measurable H := by unfold H; fun_prop
  have hg' : Measurable (g ∘ (Prod.snd : S × (ℕ → A) → _)) := hg.comp measurable_snd
  have ht : ∀ᵐ x ∂ν.prod (iid p),
      H ((v (walk R x),letter x), g (walk R x).2) = g x.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hq] with x hx
    exact hx.symm
  obtain ⟨t,ha,h0,hgains⟩ := monoid_gains D hR hs hm hb base hL hg hq hr he
  rw [hgains, ← D.recover hR hs hg' hH ht, ← h0]
  constructor
  · intro eq
    exact nonpos_iff_eq_zero.mp (eq ▸ Finset.single_le_sum
      (f := t) (fun _ _ ↦ zero_le _) (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)))
  · intro eq
    exact Finset.sum_eq_zero fun i _ ↦ nonpos_iff_eq_zero.mp ((ha (Nat.zero_le i)).trans_eq eq)

end FlagRecovery.Increments
end
