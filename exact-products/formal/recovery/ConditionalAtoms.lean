import Forecasts
import ConditionalPairs
import RelativeChannels

/-! ### IncrementEvent -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → Z} {v : X → Y}

def hits (μ : Measure X) [IsFiniteMeasure μ] (v : X → Y) (g : X → Z) :=
  {x | 0 < posterior μ v g (v x) {g x}}

lemma hits_map (μ : Measure X) [IsProbabilityMeasure μ] (hv : Measurable v) (hg : Measurable g) :
    MeasurableSet (hits μ v g) := by
  let κ := (posterior μ v g).comap v hv
  have h : Measurable (fun x ↦ κ x (Prod.mk x ⁻¹' {t : X × Z | t.2 = g t.1})) :=
    Kernel.measurable_kernel_prodMk_left (measurable_relation measurable_snd (hg.comp measurable_fst))
  exact measurableSet_lt measurable_const h

variable {T : X → X} {A : Type*} [MeasurableSpace A] {a : X → A}
    {H : (Y × A) × Z → Z}

lemma propagate (D : Record μ v T a) (hg : Measurable g) (hH : Measurable H)
    (he : ∀ᵐ x ∂μ, H ((v (T x), a x), g (T x)) = g x)
    (hi : excess μ v a g ≠ ∞) :
    T ⁻¹' hits μ v g ≤ᵐ[μ] hits μ v g := by
  have h := (klDiv_ne_top_iff.mp hi).1
  have heq := joint_posterior (μ := μ) (v := fun x ↦ (v x,a x)) hg
  rw [heq] at h
  have hw := D.observable.prodMk D.letter
  filter_upwards [ae_of_ae_map hw.aemeasurable h.kernel_of_compProd,
    pair_update D hg hH he,he] with x hx hx' hx'' hh
  change 0 < posterior μ v g (v x) {g x}
  by_contra hn
  have hp := hx (s := {g x}) (nonpos_iff_eq_zero.mp (not_lt.mp hn))
  rw [hx',Measure.map_apply (show Measurable (fun z ↦ H ((v (T x), a x), z))
      from hH.comp (measurable_const.prodMk measurable_id))
    (measurableSet_singleton _)] at hp
  have e : {g (T x)} ⊆ (fun z ↦ H ((v (T x), a x),z)) ⁻¹' {g x} :=
    singleton_subset_iff.mpr hx''
  exact (show 0 < posterior μ v g (v (T x)) {g (T x)} from hh).not_ge
    ((measure_mono e).trans hp.le)

end FlagRecovery.Increments
end

/-! ### IncrementShiftSet -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Barrier.Address

variable {A : Type*} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {S : Set (ℕ → A)}

lemma whole_shift (hs : MeasurableSet S) (h : tailSeq 1 ⁻¹' S ≤ᵐ[iid p] S)
    (n : ℕ) : tailSeq n ⁻¹' S =ᵐ[iid p] S := by
  have h1 : tailSeq 1 ⁻¹' S =ᵐ[iid p] S := by
    apply ae_eq_of_ae_subset_of_measure_ge h _ ((measurable_tailSeq 1) hs).nullMeasurableSet
      (measure_ne_top _ _)
    rw [← Measure.map_apply (measurable_tailSeq 1) hs,tail_stationary]
  induction n with
  | zero =>
    rw [← times]
    exact EventuallyEq.rfl
  | succ n ih =>
    have h' : ∀ᵐ w ∂(iid p).map (tailSeq 1), (tailSeq n ⁻¹' S) w = S w := by
      rw [tail_stationary]
      exact ih
    rw [← times,Function.iterate_succ,times]
    filter_upwards [ae_of_ae_map (measurable_tailSeq 1).aemeasurable h', h1] with w h' h''
    exact h'.trans h''

lemma block_independent (hs : MeasurableSet S) (h : tailSeq 1 ⁻¹' S ≤ᵐ[iid p] S)
    {n : ℕ} {B : Set (Fin n → A)} (hb : MeasurableSet B) :
    iid p ((takeWord n ⁻¹' B) ∩ S) = iid p (takeWord n ⁻¹' B) * iid p S := by
  have eq : ((takeWord n ⁻¹' B) ∩ S : Set (ℕ → A)) =ᵐ[iid p]
      ((takeWord n ⁻¹' B) ∩ (tailSeq n ⁻¹' S) : Set (ℕ → A)) := by
    filter_upwards [whole_shift hs h n] with w hw
    exact congrArg (fun u ↦ (w ∈ takeWord n ⁻¹' B) ∧ u) hw.symm
  rw [measure_congr eq]
  have e := congrArg (fun μ : Measure ((Fin n → A) × (ℕ → A)) ↦ μ (B ×ˢ S)) (cut p n)
  dsimp only at e
  rw [Measure.map_apply ((measurable_takeWord n).prodMk (measurable_tailSeq n)) (hb.prod hs),
    Measure.prod_prod,Measure.map_apply (measurable_takeWord n) hb] at e
  exact e

end FlagRecovery.Increments
end

/-! ### IncrementZeroOne -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Barrier.Address

variable {A : Type*} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {S : Set (ℕ → A)}

lemma zero_one (hs : MeasurableSet S) (h : tailSeq 1 ⁻¹' S ≤ᵐ[iid p] S)
    (hp : 0 < iid p S) : iid p S = 1 := by
  have h' : (iid p).restrict S = iid p S • iid p := by
    let C := squareCylinders (fun _ : ℕ ↦ {s : Set A | MeasurableSet s})
    refine ext_of_generate_finite C generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ _ hs _ ht _ ↦ MeasurableSet.inter hs ht)
        (fun _ ↦ MeasurableSet.univ)) ?_ (by simp)
    intro E hE
    have hm : MeasurableSet E := by
      rw [← generateFrom_squareCylinders (α := fun _ : ℕ ↦ A)]
      exact MeasurableSpace.measurableSet_generateFrom hE
    rw [Measure.restrict_apply hm,Measure.smul_apply,smul_eq_mul,mul_comm]
    obtain ⟨I,t,ht,rfl⟩ := hE
    obtain ⟨b,hb⟩ := I.finite_toSet.bddAbove
    let T : Fin (b+1) → Set A := fun i ↦ if i.val ∈ I then t i.val else univ
    have ht' (i : Fin (b+1)) : MeasurableSet (T i) := by
      unfold T
      split
      · exact ht i.val (mem_univ _)
      · exact .univ
    have eq : (I : Set ℕ).pi t = takeWord (b+1) ⁻¹' (Set.univ.pi T) := by
      ext w
      constructor
      · intro hw i _
        change w i.val ∈ T i
        by_cases hi : i.val ∈ I
        · simpa [T,hi] using hw i.val hi
        · simp [T,hi]
      · intro hw i hi
        have hi' : i ∈ I := hi
        have hh := hw (⟨i,Nat.lt_succ_of_le (hb hi)⟩ : Fin (b+1)) (mem_univ _)
        simpa only [takeWord,T,if_pos hi'] using hh
    rw [eq]
    exact block_independent hs h (MeasurableSet.univ_pi ht')
  have e := congrArg (fun ν : Measure (ℕ → A) ↦ ν S) h'
  simp only [Measure.restrict_apply hs, inter_self,Measure.smul_apply,smul_eq_mul] at e
  exact (ENNReal.mul_right_inj hp.ne' (measure_ne_top _ _)).mp (e.symm.trans (mul_one _).symm)

end FlagRecovery.Increments
end

/-! ### IncrementPure -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Polygon FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}

variable [MeasurableMul₂ G]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}


omit [Nonempty A] [Nonempty Y] [StandardBorelSpace A] [StandardBorelSpace Y] 
    [MeasurableMul₂ G] in
theorem pure_law (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) :
    0 < iid p (hits (iid p) v g) ↔ atomic (iid p) v g := by
  have hs := hits_map (iid p) D.observable hg
  have h : tailSeq 1 ⁻¹' hits (iid p) v g ≤ᵐ[iid p] hits (iid p) v g := by
    let H := fun t : (Y × A) × Z ↦ L t.1.2 • t.2
    have hH : Measurable H := by unfold H; fun_prop
    exact propagate D hg hH (he.mono fun _ h ↦ h.symm) hi
  constructor
  · intro hp
    exact (mem_ae_iff_prob_eq_one hs).mpr (zero_one hs h hp)
  intro ha
  rw [(mem_ae_iff_prob_eq_one hs).mp ha]
  exact zero_lt_one

end FlagRecovery.Increments
end

/-! ### IncrementGuess -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → Z} {v : X → Y}

variable {A : Type*} [MeasurableSpace A] {a : X → A}

lemma guesses (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    (hi : excess μ v a g ≠ ∞) {d : Y × A → Z} (hd : Measurable d) :
    μ {w | d (v w,a w) = g w} ≤ μ (hits μ v g) := by
  let E := {t : (Y × A) × Z | t.2 = d t.1 ∧
    posterior μ v g t.1.1 {d t.1} = 0}
  let K : Kernel (Y × A) Z := (posterior μ v g).comap (Prod.fst : Y × A → Y) measurable_fst
  have hd' : MeasurableSet {t : (Y × A) × Z | t.2 = d t.1} :=
    measurable_relation measurable_snd (hd.comp measurable_fst)
  have hm : Measurable (fun t ↦ K t {d t}) :=
    Kernel.measurable_kernel_prodMk_left hd'
  have hE : MeasurableSet E := hd'.inter
    (measurable_fst (measurableSet_eq_fun hm measurable_const))
  have h : ∀ᵐ t ∂(μ.map fun w ↦ (v w,a w)) ⊗ₘ K, t ∉ E := by
    apply (Measure.ae_compProd_iff hE.compl).mpr
    refine ae_of_all _ fun t ↦ ?_
    by_cases hz : K t {d t} = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with z he h'
      exact he h'.1
    · exact ae_of_all _ fun _ h' ↦ hz h'.2
  have h' : ∀ᵐ t ∂μ.map (fun x ↦ ((v x,a x),g x)), t ∉ E :=
    measure_eq_zero_iff_ae_notMem.mp ((klDiv_ne_top_iff.mp hi).1
      (measure_eq_zero_iff_ae_notMem.mpr h))
  apply measure_mono_ae
  filter_upwards [ae_of_ae_map ((hv.prodMk ha).prodMk hg).aemeasurable h'] with w hw he
  change 0 < posterior μ v g (v w) {g w}
  by_contra hn
  change d (v w,a w) = g w at he
  refine hw ⟨he.symm,?_⟩
  change posterior μ v g (v w) {d (v w,a w)} = 0
  rw [he,nonpos_iff_eq_zero.mp (not_lt.mp hn)]

end FlagRecovery.Increments
end
