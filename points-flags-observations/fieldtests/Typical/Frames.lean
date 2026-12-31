import Typical.Minors
import Typical.Transverse

/-! # Tight row estimates in random triangular frames -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Typical

section Frame

open Matrix LocalTest.Masked.Atlas
variable {I : Type*} [Fintype I] [LinearOrder I]
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Basis I}
theorem measurable_det {J : Type*} [Fintype J] [DecidableEq J] {A : Ω → Square J}
    (h : ∀ i j, Measurable fun w => A w i j) : Measurable fun w => (A w).det := by
  simp only [det_apply']
  apply Finset.measurable_fun_sum
  intro a _
  apply Measurable.const_mul
  apply Finset.measurable_fun_prod
  exact fun i _ => h _ _

def BorelFrame (F : Ω → Basis I) : Prop :=
  ∀ i j, Measurable fun w => (F w).val i j

theorem BorelFrame.inverse (h : BorelFrame F) : BorelFrame fun w => (F w)⁻¹ := by
  intro i j
  have hm : Measurable fun w => (F w).val.adjugate i j := by
    simp only [adjugate_apply]
    apply measurable_det
    intro k l
    by_cases hk : k = j
    · simp only [updateRow_apply,if_pos hk]
      exact measurable_const
    simp only [updateRow_apply,if_neg hk]
    exact h k l
  have h' := hm.div (measurable_det h)
  convert h' using 1
  funext w
  rw [adj_scale,smul_apply,smul_eq_mul,mul_comm,
    mul_div_cancel_right₀ _ (abs_pos.mp (volume_pos _))]

theorem BorelFrame.test (h : BorelFrame F) {n : ℕ} (s : Grade I n) (b : Grade I n → ℝ) :
    Measurable fun w => |b ⬝ᵥ plucker (F w) s| := by
  apply continuous_abs.measurable.comp
  unfold dotProduct
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.const_mul
  change Measurable fun w => compound n (F w).val i s
  simp only [coefficient]
  apply measurable_det
  exact fun _ _ => h _ _

end Frame

section Adapted

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] {p : Measure A}
    [IsProbabilityMeasure p]
open Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {T : Set A}
    {P : ∀ n, (Fin n → A) → Basis I} {F : (ℕ → A) → Basis I}
def triangle (P : ∀ n, (Fin n → A) → Basis I) (F : (ℕ → A) → Basis I)
    (n : ℕ) (w : ℕ → A) : Basis I :=
  (F w)⁻¹ * P n (takeWord n w) * F (tailSeq n w)

/-- All the flag hypotheses needed for a tight row estimate. Products
may be chosen up to sign. There is no assumption on their size here. -/
structure Adapted (p : Measure A) [IsProbabilityMeasure p]
    (P : ∀ n, (Fin n → A) → Basis I) (F : (ℕ → A) → Basis I) : Prop where
  frame : BorelFrame F
  triangular : ∀ n, ∀ᵐ w ∂iid p, Upper (triangle P F n w).val
  spanning : ∀ i, Spans (iid p) fun w => plucker (F w) (initial i)

theorem Adapted.compare (h : Adapted p P F) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T)
    (i : I) : Controlled (iid p) (fun b n w =>
      Witness i b (P n (takeWord n w)) (F (tailSeq n w))) := by
  have he : ∀ n, ∃ M : (Fin n → A) → Basis (Grade I (level i)),
      ∀ᵐ w ∂iid p, ∃ t : ℝ, (M (takeWord n w)).val *ᵥ plucker (F (tailSeq n w)) (initial i)
        = t • plucker (F w) (initial i) := by
    intro n
    refine ⟨fun u => exterior (level i) (P n u),?_⟩
    filter_upwards [h.triangular n] with w hw
    exact ⟨_,wedge_value _ _ _ i hw⟩
  unfold Witness
  apply Controlled.all
  intro a
  exact oblique hT ht (h.spanning i) he (h.frame.test (initial i))
    (fun n u => (compound (level i) (P n u).val).row a)

omit [StandardBorelSpace A] in
theorem Adapted.frames (h : Adapted p P F) :
    Controlled (iid p) (fun b n w => Bound (F w).val b ∧ Bound ((F w)⁻¹).val b ∧
      Bound (F (tailSeq n w)).val b ∧ Bound ((F (tailSeq n w))⁻¹).val b) := by
  have step (f : (ℕ → A) → Basis I) (hf : BorelFrame f)
      {a : ℕ → (ℕ → A) → (ℕ → A)} (ha : ∀ n, MeasurePreserving (a n) (iid p) (iid p)) :
      Controlled (iid p) (fun b n w => Bound (f (a n w)).val b) := by
    unfold Bound
    apply Controlled.all
    intro i
    apply Controlled.all
    intro j
    exact Controlled.stationary (hf i j) ha
  have ho := fun _ : ℕ => MeasurePreserving.id (iid p)
  exact (step _ h.frame ho).both ((step _ h.frame.inverse ho).both
    ((step _ h.frame (shift_law p)).both (step _ h.frame.inverse (shift_law p))))

def Rows (T : Basis I) (b : ℝ) : Prop := ∀ i j, |T.val i j| ≤ b * |T.val i i|

theorem Adapted.rows (h : Adapted p P F) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T) :
    Controlled (iid p) (fun b n w => Rows (triangle P F n w) b) := by
  unfold Rows
  apply Controlled.all
  intro i
  apply ((h.frames.both (h.compare hT ht i)).both (Controlled.of_ae h.triangular)).lift
  intro b hb
  obtain ⟨K,hk⟩ := ratio i b hb
  refine ⟨K,?_⟩
  rintro n w ⟨⟨⟨hv,hv',hu,_⟩,hw⟩,ht'⟩ c hc j
  exact (hk _ _ _ hu hv hv' hw ht' j).trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))

end Adapted

end LocalTest.Masked.Typical
end
