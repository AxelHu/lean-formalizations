import RenewalWords

/-! Direct finite products of countable probability laws. The recursion
uses a finite list, even when the alphabet consists of all return words. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

scoped instance listSpace (A : Type*) : MeasurableSpace (List A) := ⊤
scoped instance listSingleton (A : Type*) : MeasurableSingletonClass (List A) :=
  ⟨fun _ => trivial⟩
scoped instance blockSpace (A : Type*) : MeasurableSpace (Option A) := ⊤
scoped instance blockSingleton (A : Type*) : MeasurableSingletonClass (Option A) :=
  ⟨fun _ => trivial⟩

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (p : Measure A) [IsProbabilityMeasure p]

def draw : ℕ → Measure (List A)
  | 0 => Measure.dirac []
  | n+1 => (p.prod (draw n)).map (Function.uncurry List.cons)

omit [MeasurableSingletonClass A] [Countable A] [IsProbabilityMeasure p] in
theorem draw_cons (n : ℕ) :
    draw p (n+1) = (p.prod (draw p n)).map (Function.uncurry List.cons) := rfl

instance draw_prob (n : ℕ) : IsProbabilityMeasure (draw p n) := by
  induction n with
  | zero => rw [draw]; infer_instance
  | succ n ih =>
    rw [draw_cons]
    exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

omit [IsProbabilityMeasure p] in
theorem cons_map (n : ℕ) :
    MeasurePreserving (Function.uncurry List.cons) (p.prod (draw p n)) (draw p (n+1)) :=
  ⟨measurable_of_countable _, rfl⟩

theorem size_draw (n : ℕ) : ∀ᵐ w ∂draw p n, w.length = n := by
  induction n with
  | zero => simp [draw]
  | succ n ih =>
    rw [draw_cons]
    refine (ae_map_iff (measurable_of_countable _).aemeasurable
      (Set.to_countable _).measurableSet).mpr ?_
    exact (measurePreserving_snd.quasiMeasurePreserving.ae ih).mono
      fun z hz => congrArg Nat.succ hz

omit [IsProbabilityMeasure p] in
theorem draw_sum (n : ℕ) (F : List A → ℝ≥0∞) :
    (∫⁻ w, F w ∂draw p (n+1)) = ∑' i, p {i} * ∫⁻ w, F (i :: w) ∂draw p n := by
  rw [draw_cons,lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_prod _ (measurable_of_countable _).aemeasurable,lintegral_countable']
  exact tsum_congr fun i => mul_comm _ _

theorem draw_take (n k : ℕ) (h : n ≤ k) :
    MeasurePreserving (List.take n) (draw p k) (draw p n) := by
  induction n generalizing k with
  | zero =>
    refine ⟨measurable_of_countable _, ?_⟩
    change (draw p k).map (fun _ => []) = Measure.dirac []
    simp
  | succ n ih =>
    obtain _|k := k
    · omega
    have e := (cons_map p n).comp ((MeasurePreserving.id p).prod (ih k (by omega)))
    have a := cons_map p k
    refine ⟨measurable_of_countable _, ?_⟩
    rw [← a.map_eq,Measure.map_map (measurable_of_countable _) a.measurable]
    exact e.map_eq

theorem draw_drop (n k : ℕ) :
    MeasurePreserving (List.drop n) (draw p (n+k)) (draw p k) := by
  induction n with
  | zero =>
    simpa [Function.id_def] using (MeasurePreserving.id (draw p k))
  | succ n ih =>
    rw [Nat.succ_add]
    have a := cons_map p (n+k)
    have e := ih.comp (measurePreserving_snd (μ := p))
    refine ⟨measurable_of_countable _, ?_⟩
    rw [← a.map_eq,Measure.map_map (measurable_of_countable _) a.measurable]
    exact e.map_eq

end Renewal
end
