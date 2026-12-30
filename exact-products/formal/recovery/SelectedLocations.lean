import ProductRates
import SelectionRule
import Mathlib.Analysis.SpecificLimits.Basic

/-! ### EraseBlocks -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

variable {A : Type*} {n : ℕ} {P Q : Set (ℕ → A)}

/-- Membership requires only the first n letters. -/
def reads (n : ℕ) (P : Set (ℕ → A)) :=
  ∀ x y, (∀ i < n, x i = y i) → (x ∈ P ↔ y ∈ P)

lemma reads.compl (h : reads n P) : reads n Pᶜ :=
  fun x y he ↦ not_congr (h x y he)

lemma reads.represents (h : reads n P) : P = takeWord n ⁻¹' (takeWord n '' P) := by
  refine Set.Subset.antisymm (subset_preimage_image _ _) ?_
  rintro x ⟨y,hy,he⟩
  exact (h y x (fun i hi ↦ congrFun he ⟨i,hi⟩)).mp hy

variable [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]

lemma stationary (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    (iid p).map (tailSeq n) = iid p := by
  obtain ⟨L,hL,ht⟩ := split_iid p n
  have hs := congrArg Measure.snd ht
  rw [Measure.snd_prod] at hs
  simpa only [Measure.snd, Measure.map_map measurable_snd
    ((measurable_takeWord n).prodMk (measurable_tailSeq n)),
    Function.comp_def] using hs

variable [Finite A] [MeasurableSingletonClass A]

lemma reads.measurable (h : reads n P) : MeasurableSet P :=
  h.represents.symm ▸ (measurable_takeWord n) (Set.toFinite _).measurableSet

lemma factor (p : Measure A) [IsProbabilityMeasure p] (hp : reads n P) (hq : MeasurableSet Q) :
    iid p (P ∩ tailSeq n ⁻¹' Q) = iid p P * iid p Q := by
  obtain ⟨L,hL,ht⟩ := split_iid p n
  let E := takeWord n '' P
  have he : MeasurableSet E := (Set.toFinite _).measurableSet
  have hs (B : Set (ℕ → A)) (hb : MeasurableSet B) :
      iid p (P ∩ tailSeq n ⁻¹' B) = L E * iid p B := by
    have eq := congrArg (fun m ↦ m (E ×ˢ B)) ht
    dsimp only at eq
    rw [Measure.map_apply ((measurable_takeWord n).prodMk (measurable_tailSeq n))
      (he.prod hb), Measure.prod_prod] at eq
    conv_lhs => rw [hp.represents]
    exact eq
  have hm : iid p P = L E := by simpa using hs univ MeasurableSet.univ
  rw [hs Q hq,hm]

end FlagRecovery.Erasure
end

/-! ### EraseFrequent -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

variable {A : Type*} [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {b : ℕ} {P : Set (ℕ → A)}


omit [Finite A] [MeasurableSingletonClass A] in
lemma shifted_mass (p : Measure A) [IsProbabilityMeasure p] (i : ℕ) {Q : Set (ℕ → A)}
    (hq : MeasurableSet Q) : iid p (tailSeq i ⁻¹' Q) = iid p Q := by
  rw [← Measure.map_apply (measurable_tailSeq _) hq,stationary]

lemma repeats (hr : reads b P) (hp : 0 < iid p P) :
    ∀ᵐ w ∂iid p, ∀ i, ∃ j ≥ i, j ∈ hits P w := by
  let E := {w | ∀ i, tailSeq i w ∉ P}
  have hm : MeasurableSet E := by
    unfold E
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i ↦ ((measurable_tailSeq i) hr.measurable).compl
  have h0 : iid p E = 0 := by
    have sub : E ⊆ Pᶜ ∩ tailSeq b ⁻¹' E := by
      intro w h
      exact ⟨h 0, fun i ↦ by rw [tail_add]; exact h _⟩
    have h := measure_mono (μ := iid p) sub
    rw [factor p hr.compl hm,mul_comm] at h
    by_contra hz
    have hsmall : iid p Pᶜ < 1 := by
      rw [prob_compl_eq_one_sub hr.measurable]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
    have ht := ENNReal.mul_lt_mul_right hz (measure_ne_top _ _) hsmall
    rw [mul_one] at ht
    exact ht.not_ge h
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  refine measure_mono_null (t := tailSeq i ⁻¹' E) ?_ ((shifted_mass p i hm).trans h0)
  intro w h j
  rw [tail_add]
  exact fun he ↦ h ⟨j+i,by omega,he⟩

/-- A positive finite cylinder on which the next b sites are all
ineligible supplies cuts arbitrarily far ahead. -/
lemma gaps_of {r : ℕ} {Q : Set (ℕ → A)} (hq : reads r Q) (hp : 0 < iid p Q)
    (h : ∀ w ∈ Q, ∀ i < b, tailSeq i w ∉ P) :
    ∀ᵐ w ∂iid p, gaps b (hits P w) := by
  filter_upwards [repeats hq hp] with w hw
  intro i
  obtain ⟨k,hk,hk'⟩ := hw i
  refine ⟨k,hk,fun j hj hj' ↦ ?_⟩
  have ha := h (tailSeq k w) hk' (j-k) (by omega)
  rw [tail_add,Nat.sub_add_cancel hj] at ha
  exact ha

end FlagRecovery.Erasure
end

/-! ### EraseAtoms -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

variable {A : Type*} [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {b : ℕ} {P : Set (ℕ → A)}


def recurring (S : Set ℕ) := ∀ i, ∃ j ≥ i, j ∈ S

def prescribes (P : Set (ℕ → A)) (S : Set ℕ) :=
  {w : ℕ → A | S ⊆ hits P w}

omit [Finite A] [MeasurableSingletonClass A] in
lemma measurable_prescribes (hp : MeasurableSet P) (S : Set ℕ) :
    MeasurableSet (prescribes P S) := by
  change MeasurableSet {w | ∀ i, i ∈ S → i ∈ hits P w}
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  exact MeasurableSet.iInter fun _ : i ∈ S ↦ hits_measurable hp i

lemma interval_cost (hr : reads b P) (p : Measure A) [IsProbabilityMeasure p]
    (n : ℕ) {S : Set ℕ} (hu : recurring S) :
    iid p (prescribes P S) ≤ iid p P ^ n := by
  induction n generalizing S with
  | zero => exact (prob_le_one).trans (pow_zero _).symm.le
  | succ n ih =>
    obtain ⟨i,_,hi⟩ := hu 0
    let U := {j | j+b+i ∈ S}
    have hv : recurring U := by
      intro k
      obtain ⟨j,hj,hj'⟩ := hu (k+b+i)
      refine ⟨j-i-b,by omega,?_⟩
      change j-i-b+b+i ∈ S
      rwa [show j-i-b+b+i = j by omega]
    let V := prescribes P U
    have hm : MeasurableSet V := measurable_prescribes hr.measurable U
    have hx : prescribes P S ⊆ tailSeq i ⁻¹' (P ∩ tailSeq b ⁻¹' V) := by
      intro w hw
      refine ⟨hw hi,?_⟩
      intro j hj
      change tailSeq j (tailSeq b (tailSeq i w)) ∈ P
      rw [tail_add,tail_add]
      exact hw hj
    have h := measure_mono (μ := iid p) hx
    rw [shifted_mass p i (hr.measurable.inter ((measurable_tailSeq b) hm)),
      factor p hr hm] at h
    rw [pow_succ']
    exact h.trans (mul_le_mul_right (ih hv) _)

theorem fixed_sites_null (hr : reads b P) (hp : 0 < iid p P) (h1 : iid p P < 1)
    (hb : 0 < b) (hg : ∀ᵐ w ∂iid p, gaps b (hits P w)) (s : ℕ → Bool) :
    iid p {w | sites b P w = s} = 0 := by
  let S := {i | s i = true}
  by_cases hs : recurring S
  · have hu : iid p (prescribes P S) = 0 := by
      refine le_antisymm ?_ bot_le
      exact ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1)
        (Eventually.of_forall fun n ↦ interval_cost hr p n hs)
    refine measure_mono_null ?_ hu
    intro w hw i hi
    exact entry (site_iff.mp ((congrFun hw i).trans hi))
  suffices ∀ᵐ w ∂iid p, sites b P w ≠ s by simpa only [ae_iff, not_not] using this
  filter_upwards [hg,repeats hr hp] with w hw hu
  intro he
  apply hs
  intro i
  obtain ⟨j,hj,hj'⟩ := hu i
  obtain ⟨k,hk,_,hk'⟩ := blocked hw hb hj'
  exact ⟨k,hj.trans hk,(congrFun he k).symm.trans (site_iff.mpr hk')⟩

end FlagRecovery.Erasure
end

/-! ### EraseOrigin -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

variable {A : Type*} [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {b : ℕ} {P : Set (ℕ → A)}


omit [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A] in
lemma sites_tail (w : ℕ → A) (n : ℕ) : sites b P (tailSeq n w) = tailSeq n (sites b P w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm n 1,← tail_add,sites_move,ih,tail_add]

lemma site_positive (hr : reads b P) (hp : 0 < iid p P) (hb : 0 < b)
    (hg : ∀ᵐ w ∂iid p, gaps b (hits P w)) :
    0 < iid p {w | sites b P w 0 = true} := by
  by_contra! hz
  have hm : MeasurableSet {w | sites b P w 0 = true} := by
    simpa only [site_iff] using chosen_event (b := b) (hits_measurable hr.measurable) 0
  have hnone : ∀ᵐ w ∂iid p, ∀ j, sites b P w j ≠ true := by
    apply ae_all_iff.mpr
    intro j
    rw [ae_iff]
    simp only [not_not]
    have he : {w | sites b P w j = true} = tailSeq j ⁻¹' {w | sites b P w 0 = true} := by
      ext w
      simp only [mem_preimage,mem_setOf_eq,sites_tail]
      simp [tailSeq]
    rw [he,shifted_mass p j hm]
    exact le_bot_iff.mp hz
  obtain ⟨w,hw,he,hu⟩ := (hg.and (hnone.and (repeats hr hp))).exists
  obtain ⟨i,_,hi⟩ := hu 0
  obtain ⟨j,_,_,hj⟩ := blocked hw hb hi
  exact he j (site_iff.mpr hj)

end FlagRecovery.Erasure
end
