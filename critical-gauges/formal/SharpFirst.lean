import SharpSurvival

/-!
## The first-return time

Zero is reserved for a path that never returns. Its event need not be a
finite-prefix event and has probability zero. The positive slices are
genuine stopping-time events.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I G : Type*} [Group G] {q : I → G} {u : ℕ → I}

def hit (q : I → G) (u : ℕ → I) (k : ℕ) :=
  0 < k ∧ state q (readWord u k) = 1

open Classical in
def firstReturn (q : I → G) (u : ℕ → I) :=
  if h : ∃ k, hit q u k then Nat.find h else 0

theorem first_hit (h : 0 < firstReturn q u) : hit q u (firstReturn q u) := by
  classical
  unfold firstReturn at h ⊢
  split
  · exact Nat.find_spec _
  · simp_all

theorem first_min {k : ℕ} (h : hit q u k) :
    0 < firstReturn q u ∧ firstReturn q u ≤ k := by
  classical
  have ex : ∃ l, hit q u l := ⟨_,h⟩
  rw [firstReturn,dif_pos ex]
  exact ⟨(Nat.find_spec ex).1,Nat.find_min' ex h⟩

theorem first_used (u : ℕ → I) (i : ℕ) (hi : i < firstReturn q u) : u ∈ survive q i :=
  fun k pk le eq => hi.not_ge ((first_min (q := q) (u := u) (k := k)
    ⟨pk,eq⟩).2.trans le)

theorem first_slice (q : I → G) (n : ℕ) :
    {u | firstReturn q u = n+1} =
      survive q n ∩ {u | state q (readWord u (n+1)) = 1} := by
  ext x
  constructor
  · intro h
    change firstReturn q x = n+1 at h
    refine ⟨first_used _ _ (by omega),?_⟩
    have good := (first_hit (q := q) (u := x) (by omega)).2
    rwa [h] at good
  · rintro ⟨before,atN⟩
    obtain ⟨pos,le⟩ := first_min (q := q) (u := x) (k := n+1) ⟨by omega,atN⟩
    refine le_antisymm le (Nat.succ_le_of_lt ?_)
    by_contra! small
    exact before _ pos small (first_hit pos).2

variable [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
  {p : Measure I} [IsProbabilityMeasure p]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

theorem return_past (hq : Continuous q) (n : ℕ) :
    PastEvent {u | firstReturn q u = n+1} (n+1) := by
  rw [first_slice]
  apply ((survive_past hq n).wider (Nat.le_succ _)).inter
  refine ⟨((isOpen_discrete ({1} : Set G)).preimage
    (continuous_state hq _)).measurableSet, ?_⟩
  intro x y eq
  simp only [Set.mem_setOf,read_fixed eq]

theorem measurable_return (hq : Continuous q) : Measurable (firstReturn q) := by
  have single (n : ℕ) : MeasurableSet {u | firstReturn q u = n} := by
    cases n with
    | succ n => exact (return_past hq n).measurable
    | zero =>
      have eq : {u | firstReturn q u = 0} = (⋃ n, {u | firstReturn q u = n+1})ᶜ := by
        ext x
        simp only [Set.mem_setOf,Set.mem_compl_iff,Set.mem_iUnion]
        cases firstReturn q x <;> simp
      rw [eq]
      exact (MeasurableSet.iUnion (fun n => (return_past hq n).measurable)).compl
  intro s _
  rw [← Set.biUnion_preimage_singleton]
  exact MeasurableSet.biUnion (Set.to_countable _) fun i _ => single i

variable [Finite G]

theorem returns_ae (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p] :
    ∀ᵐ u ∂iid p, 0 < firstReturn q u := by
  obtain ⟨b,hb⟩ := return_tail hq p
  have small := ENNReal.tendsto_ofReal (hb.summable.tendsto_atTop_zero.pow 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0), ENNReal.ofReal_zero] at small
  rw [ae_iff]
  refine le_bot_iff.mp (ge_of_tendsto' small fun n => ?_)
  apply le_trans _ (hb.bound n)
  apply measure_mono
  intro x bad i hi _ eq
  exact bad (first_min (q := q) (u := x) (k := i) ⟨hi,eq⟩).1

theorem return_square (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p]
    {m : I → ℝ} (hm : Measurable m) (sq : Integrable (fun x => m x ^ 2) p) :
    Integrable (fun u => (stopped m (firstReturn q) u)^2) (iid p) := by
  obtain ⟨b,hb⟩ := return_tail hq p
  exact hb.stopped_square hm (measurable_return hq) first_used sq

theorem return_integrable (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p] :
    Integrable (fun u => (firstReturn q u : ℝ)) (iid p) := by
  have sq := return_square hq p (m := fun _ => 1) measurable_const (integrable_const _)
  simp only [stopped,sum_const,card_range,nsmul_eq_mul,mul_one] at sq
  apply (integrable_const (1:ℝ) |>.add sq).mono'
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_return hq)).aestronglyMeasurable
  filter_upwards with u
  change ‖(firstReturn q u : ℝ)‖ ≤ 1 + (firstReturn q u : ℝ)^2
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  nlinarith [sq_nonneg ((firstReturn q u : ℝ) - 1)]

end FlagRecovery.Barrier.Passage.Sharp
end
