import SharpFlip

/-!
## Distribution of the reversed first-return word

Reversal is an iid coordinate permutation on each fixed-length slice.
The images of these slices are exactly the inverse-quotient slices modulo
null sets. Both the full one-sided input and the excursion length therefore
retain their laws.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp.Tape
open Address

variable {I G : Type*} [Group G] [MeasurableSpace I] {q : I → G}

def turn (q : I → G) (x : ℕ → I) := flipPrefix (firstReturn q x) x

theorem flip_law (p : Measure I) [IsProbabilityMeasure p] (n : ℕ) :
    MeasurePreserving (flipPrefix n) (iid p) (iid p) :=
  reindex p (flip_twice n).injective

variable [TopologicalSpace I] [SecondCountableTopology I] [BorelSpace I]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

theorem turn_measurable (hq : Continuous q) : Measurable (turn q) := by
  let f : (ℕ → I) × ℕ → ℕ → I := fun a => flipPrefix a.2 a.1
  have mf : Measurable f := measurable_from_prod_countable_left fun n =>
    measurable_pi_lambda _ fun i => measurable_pi_apply (flipIndex n i)
  exact mf.comp (measurable_id.prodMk (measurable_return hq))

variable [Finite G] (p : Measure I) [IsProbabilityMeasure p]

theorem turn_law (hq : Continuous q) : MeasurePreserving (turn q) (iid p) (iid p) := by
  have hi : Continuous q⁻¹ := hq.inv
  have m := turn_measurable hq
  refine ⟨m,?_⟩
  ext B mb
  rw [Measure.map_apply m mb,split_mass hq p (fun n => (m mb).inter (return_past hq n).measurable),
    split_mass hi p (fun n => mb.inter (return_past hi n).measurable)]
  refine tsum_congr fun n => ?_
  have s := flip_law p (n+1)
  have ms : MeasurableSet (B ∩ slice q⁻¹ n) := mb.inter (return_past hi n).measurable
  rw [← s.measure_preimage ms.nullMeasurableSet]
  apply measure_congr
  filter_upwards [loop_ae hq p,s.quasiMeasurePreserving.ae (loop_ae hi p)] with x good good'
  apply propext
  change (turn q x ∈ B ∧ firstReturn q x = n+1) ↔
    flipPrefix (n+1) x ∈ B ∧ firstReturn q⁻¹ (flipPrefix (n+1) x) = n+1
  constructor
  · rintro ⟨hx,time⟩
    exact ⟨by simpa only [turn,time] using hx,first_flip good time⟩
  · rintro ⟨hx,time⟩
    have t := first_flip good' time
    rw [inv_inv,flip_involutive] at t
    exact ⟨by simpa only [turn,t] using hx,t⟩

theorem turn_time (hq : Continuous q) :
    ∀ᵐ x ∂iid p, firstReturn q⁻¹ (turn q x) = firstReturn q x :=
  (loop_ae hq p).mono fun _ good => first_flip good rfl

theorem turn_mean (hq : Continuous q) : meanTime p q⁻¹ = meanTime p q := by
  have h := turn_law p hq
  let f := fun x => (firstReturn q⁻¹ x : ℝ)
  have mf : Measurable f := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_return hq.inv)
  calc
    _ = ∫ x, f x ∂(iid p).map (turn q) := by rw [h.map_eq]; rfl
    _ = ∫ x, f (turn q x) ∂iid p := integral_map h.measurable.aemeasurable mf.aestronglyMeasurable
    _ = _ := integral_congr_ae ((turn_time p hq).mono fun _ e => congrArg Nat.cast e)

theorem turn_read (hq : Continuous q) :
    ∀ᵐ x ∂iid p, readLoop p (show Continuous q⁻¹ from hq.inv) (turn q x) =
      reverseLoop (readLoop p hq x) := by
  have hi : Continuous q⁻¹ := hq.inv
  filter_upwards [loop_ae hq p,(turn_law p hq).quasiMeasurePreserving.ae (loop_ae hi p),
    turn_time p hq] with x hx hy e
  apply Subtype.ext
  rw [readLoop,dif_pos hy,hy.choose_spec,e,readLoop,dif_pos hx]
  exact (flip_read _ x).trans (congrArg List.reverse hx.choose_spec.symm)

end FlagRecovery.Barrier.Passage.Sharp.Tape
end
