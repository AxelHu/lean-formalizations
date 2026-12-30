import ConditionalAtoms
import MinimumRankReading
import EssentialRank

/-! ### IncrementClassification -/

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


open FlagRecovery.PositionTail

variable (K : Rank G Z) {k : ℕ}

omit [MeasurableMul₂ G] in
lemma positive_guess (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) {n : ℕ} {d : Y × (Fin n → A) → Z}
    (hd : Measurable d) (hp : 0 < chance p v g n d) : atomic (iid p) v g := by
  have hf : excess (iid p) v (takeWord n) g ≠ ∞ := by
    have h := gains D hg n
    unfold amount at h
    rw [track,Function.comp_id] at h
    rw [h]
    apply ENNReal.sum_ne_top.mpr
    intro j _
    have hl : stepInfo p v g j ≤ spent p v g := by
      apply ((value_limit D hL hg he).1 (Nat.zero_le j)).trans_eq
      exact gain_zero D hg
    exact ne_top_of_le_ne_top hi hl
  apply (pure_law D hL hg he hi).mp
  exact hp.trans_le (guesses D.observable (measurable_takeWord n) hg hf hd)

include K in
theorem classification (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) :
    (floorInfo p v g = 0 ↔ entropy (iid p) v g ≠ ∞) ∧
    (floorInfo p v g = 0 ↔ atomic (iid p) v g) ∧
    (floorInfo p v g = 0 ↔ 0 < iid p (hits (iid p) v g)) ∧
    (floorInfo p v g = 0 ↔ ∃ (n : ℕ) (d : Y × (Fin n → A) → Z),
      Measurable d ∧ 0 < chance p v g n d) := by
  have h := finite_entropy K D hL hg he hi
  have e : floorInfo p v g = 0 ↔ atomic (iid p) v g :=
    ⟨fun hz ↦ atom_of_entropy D.observable hg (h.mp hz),atomic_rate K D hL hg he hi⟩
  refine ⟨h,e,e.trans (pure_law D hL hg he hi).symm,?_⟩
  rw [e]
  constructor
  · intro ha
    obtain ⟨k,m,_,ht,hk⟩ := essential K p hL
    obtain ⟨d,hd,hr⟩ := succeeds K D hL hg he ha hk m
    exact ⟨m,d,hd,(tsub_pos_iff_lt.mpr ht).trans_le hr⟩
  rintro ⟨_,d,hd,hp⟩
  exact positive_guess D hL hg he hi hd hp

end FlagRecovery.Increments
end

/-! ### IncrementEuclidean -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Polygon FlagRecovery.Barrier.Address FlagRecovery.PositionTail

variable {Y A G E : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G]
    [Monoid G] [MulAction G E] [MeasurableSMul₂ G E] [MeasurableMul₂ G]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G} {F : G → E →L[ℝ] E}
    {v : (ℕ → A) → Y} {g : (ℕ → A) → E}

/-- Singular actions are allowed. One successful finite-length guess implies
an exact common decoder on every minimum-rank prefix and a geometric bound
on the probability of not having reached such a prefix. -/
theorem affine_classification (hF : ∀ U, IsOpen U → MeasurableSet (F ⁻¹' U))
    (h : ∀ (u : G) (x : E), u • x = F u x + u • (0:E))
    (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) :
    (floorInfo p v g = 0 ↔ entropy (iid p) v g ≠ ∞) ∧
    (floorInfo p v g = 0 ↔ atomic (iid p) v g) ∧
    (floorInfo p v g = 0 ↔ 0 < iid p (hits (iid p) v g)) ∧
    (floorInfo p v g = 0 ↔ ∃ (n : ℕ) (d : Y × (Fin n → A) → E),
      Measurable d ∧ 0 < chance p v g n d) ∧
    (∃ (k m : ℕ) (q : ℝ≥0∞), 0 < m ∧ q < 1 ∧
      (∀ n, ∀ᵐ w ∂iid p, k ≤ dimension (F (productAt L n w))) ∧
      (∀ n, iid p {w | k < dimension (F (productAt L n w))} ≤ q^(n/m)) ∧
      (∀ n, floorInfo p v g ≤ stepInfo p v g n ∧
        stepInfo p v g n ≤ floorInfo p v g + spent p v g * q^(n/m)) ∧
      (floorInfo p v g = 0 →
        (∃ d : G × Y → E, Measurable d ∧ ∀ n, ∀ᵐ w ∂iid p,
          dimension (F (productAt L n w)) = k →
            d (productAt L n w,v (tailSeq n w)) = g w) ∧
        ∀ n, ∃ d : Y × (Fin n → A) → E, Measurable d ∧
          1 - q^(n/m) ≤ chance p v g n d)) := by
  let K := affineRank hF h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := classification K D hL hg he hi
  obtain ⟨k,m,hm,hq,hk⟩ := essential K p hL
  refine ⟨h₁,h₂,h₃,h₄,k,m,waiting K p L k m,hm,hq,hk,wait_geometric K p hL k m,?_,?_⟩
  · exact fun n ↦ ⟨iInf_le _ n,(floor_bound K D hL hg he hi hk n).trans
      (add_le_add le_rfl (mul_le_mul_right (wait_geometric K p hL k m n) _))⟩
  intro hz
  have ha := h₂.mp hz
  refine ⟨rank_reader K D hL hg he ha hk,fun n ↦ ?_⟩
  obtain ⟨d,hd,hr⟩ := succeeds K D hL hg he ha hk n
  exact ⟨d,hd,(tsub_le_tsub_left (wait_geometric K p hL k m n) _).trans hr⟩

end FlagRecovery.Increments
end
