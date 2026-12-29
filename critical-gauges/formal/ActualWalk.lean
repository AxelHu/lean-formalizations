import SignedMoments
import SignedContinuous

/-! A concrete instance of the normalized matrix walk. The only algebraic
density hypothesis concerns the original matrix marginal. -/
noncomputable section
open MeasureTheory Filter Topology Module
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
open Critical.Selected.Spectral Critical.Shuffle
namespace Critical.Returns
variable {d : ℕ}
variable [MeasurableSpace (Endo d)] [BorelSpace (Endo d)]
  {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
  {p : Measure (M × A)} [IsProbabilityMeasure p] {B : M × A → Endo d}

def DensePositive (p : Measure (M × A)) (hd : 0 < d) (B : M × A → Endo d)
    (inj : ∀ i, Function.Injective (B i)) :=
  DenseIn entries (Set.range (fun w : Loop (p.map (unitLetter B inj)) polarity =>
    liftWord hd w.val))

omit [MeasurableSpace (Endo d)] [BorelSpace (Endo d)] [MeasurableSpace M] [MeasurableSpace A] in
theorem raw_equals (B : M × A → Endo d) (inj : ∀ i, Function.Injective (B i))
    (x : ℕ → M × A) (n : ℕ) :
    raw (readWord (unitLetter B inj ∘ x) n) = prefixMap B x n := by
  rw [read_map,raw,FlagRecovery.Barrier.Passage.cylinder,List.map_map]
  rfl

def actualWalk (hd : 0 < d) (mb : Measurable B) (inj : ∀ i, Function.Injective (B i))
    (dense : DensePositive p hd B inj) (moment : MatrixMoment p B) :
    Walk p (fun n x => spectrum B d n (unpack x)) (unitLetter B inj) polarity where
  mg := mb.subtype_mk
  hq := polarity_cont
  scale x := removeLog (B x)
  ms := ((det_measurable mb).log.div_const _)
  ss := log_second mb moment
  C := liftWord hd
  ct := lift_cont hd
  one := lift_empty hd
  app := lift_append hd
  dense := dense
  cost := totalCost
  pos := cost_nonneg
  mc := meas_cost
  sc := cost_second mb inj moment
  bound := bound_word hd
  read n x ok i := by
    rw [cartan_word hd _ ok,raw_equals,neutral_logs _ (prefix_injective inj x n)]
    have eq : removeLog (prefixMap B x n) =
        ∑ j ∈ Finset.range n, removeLog (B (x j)) := by
      rw [removeLog,log_det_prefix inj,Finset.sum_div]
      rfl
    rw [eq,sub_add_cancel]
    rfl

end Critical.Returns
