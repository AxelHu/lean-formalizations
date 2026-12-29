import ShuffleTest
import Mathlib.Probability.Independence.InfinitePi

/-! A block permutation may use an arbitrary independent random medium.
The number of completed blocks read at an observation time can depend on
both the stream and the medium. -/
noncomputable section
open MeasureTheory ProbabilityTheory Measure Finset
namespace Critical.Shuffle

variable {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (p : Measure I) [IsProbabilityMeasure p] (ν : Measure Ω) [IsProbabilityMeasure ν]

abbrev letters (p : Measure I) [IsProbabilityMeasure p] := infinitePi (fun _ : ℕ => p)

theorem rearrange {π : ℕ → ℕ} (hp : Function.Injective π) :
    MeasurePreserving (fun x : ℕ → I => x ∘ π) (letters p) (letters p) := by
  have ind : iIndepFun (fun i (x : ℕ → I) => x i) (letters p) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have meas (i : ℕ) : Measurable (fun x : ℕ → I => x (π i)) := measurable_pi_apply _
  have eq := (iIndepFun_iff_map_fun_eq_infinitePi_map meas).mp (ind.precomp hp)
  refine ⟨measurable_pi_lambda _ meas,eq.trans ?_⟩
  have each (i : ℕ) : (letters p).map (fun x => x (π i)) = p :=
    (measurePreserving_eval_infinitePi (fun _ => p) (π i)).map_eq
  simp_rw [each]

def exchanged (π : Ω → ℕ → ℕ) (u : Ω × (ℕ → I)) := u.2 ∘ π u.1

theorem exchanged_law {π : Ω → ℕ → ℕ} (meas : ∀ i, Measurable fun w => π w i)
    (inj : ∀ w, Function.Injective (π w)) :
    MeasurePreserving (exchanged π) (ν.prod (letters p)) (letters p) := by
  have me : Measurable (exchanged π : Ω × (ℕ → I) → ℕ → I) := by
    have ev : Measurable (fun z : ℕ × (ℕ → I) => z.2 z.1) :=
      measurable_from_prod_countable_right fun i => measurable_pi_apply i
    exact measurable_pi_lambda _ fun i =>
      ev.comp (((meas i).comp measurable_fst).prodMk measurable_snd)
  refine ⟨me,?_⟩
  ext s hs
  rw [Measure.map_apply me hs,Measure.prod_apply (hs.preimage me)]
  have eq (w : Ω) : letters p (Prod.mk w ⁻¹' (exchanged π ⁻¹' s)) = letters p s :=
    (rearrange p (inj w)).measure_preimage hs.nullMeasurableSet
  simp_rw [eq]
  simp

omit [MeasurableSpace I] in
/-- Every additive signal has identical
values at the common observation times. -/
theorem same_bill (z : I → ℝ) (x : ℕ → I) (π : Equiv.Perm ℕ) (m : ℕ)
    (closed : ∀ i, π i < m ↔ i < m) :
    ∑ i ∈ range m, z (x i) = ∑ i ∈ range m, z ((x ∘ π) i) := by
  symm
  apply sum_nbij' π π.symm
  · simpa only [mem_range] using fun i => (closed i).mpr
  · intro i hi
    rw [mem_range,← closed,Equiv.apply_symm_apply]
    exact mem_range.mp hi
  · exact fun _ _ => π.symm_apply_apply _
  · exact fun _ _ => π.apply_symm_apply _
  · exact fun _ _ => rfl

end Critical.Shuffle
