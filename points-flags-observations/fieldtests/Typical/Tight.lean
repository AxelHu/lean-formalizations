import Typical.Frames

/-! # Rounding the diagonal and controlling the cost of the labels -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Typical

section Round

open Matrix LocalTest.Masked.Atlas
variable {I : Type*} [Fintype I] [LinearOrder I]
def tags (T : Basis I) (i : I) : ℤ := ⌊log |T.val i i|⌋

def scales (j : I → ℤ) : Basis I := stretch (fun i => (j i:ℝ))
def rounded (T : Basis I) := (scales (tags T))⁻¹ * T

theorem rounded_entry (T : Basis I) (i j : I) :
    (rounded T).val i j = exp (-(tags T i:ℝ)) * T.val i j := by
  unfold rounded scales
  rw [Units.val_mul]
  exact diagonal_mul _ T.val i j

theorem rounded_diag {T : Basis I} (h : Upper T.val) (i : I) :
    1 ≤ |(rounded T).val i i| ∧ |(rounded T).val i i| ≤ exp 1 := by
  rw [rounded_entry,abs_mul,abs_of_pos (exp_pos _)]
  have hx := h.nonzero i
  set a := log |T.val i i|
  have he : exp (-(tags T i : ℝ)) * |T.val i i| = exp (-(tags T i : ℝ) + a) := by
    rw [exp_add,exp_log (abs_pos.mpr hx)]
  rw [he,one_le_exp_iff,exp_le_exp]
  change 0 ≤ -(⌊a⌋:ℝ)+a ∧ -(⌊a⌋:ℝ)+a ≤ 1
  constructor <;> linarith [Int.floor_le a,Int.lt_floor_add_one a]

theorem rounded_det {T : Basis I} (h : Upper T.val) :
    1 ≤ |(rounded T).val.det| := by
  have h' : Upper (rounded T).val := by
    intro i j hij
    rw [rounded_entry,h i j hij,mul_zero]
  rw [h'.det,Finset.abs_prod]
  exact Finset.one_le_prod (fun i _ => (rounded_diag h i).1)

theorem rounded_bound {T : Basis I} {b : ℝ} (hb : 1 ≤ b)
    (h : Upper T.val) (hr : Rows T b) :
    Bound (rounded T).val (b * exp 1) := by
  intro i j
  rw [rounded_entry,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (hr i j) (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  have he := (rounded_diag h i).2
  rw [rounded_entry,abs_mul,abs_of_pos (exp_pos _)] at he
  exact mul_le_mul_of_nonneg_left he (zero_le_one.trans hb)

end Round

section Bridge

open Matrix LocalTest.Masked.Atlas
variable {I : Type*} [Fintype I] [LinearOrder I]
theorem cof_bound {A : Basis I} {b : ℝ} (hb : 1 ≤ b)
    (h : Bound A.val b) (hd : 1 ≤ |A.val.det|) :
    Bound (A⁻¹).val ((Fintype.card I).factorial * b^(Fintype.card I)) := by
  intro i j
  have hh := adj_box hb h i j
  rw [adj_scale,smul_apply,smul_eq_mul,abs_mul] at hh
  exact (le_mul_of_one_le_left (abs_nonneg _) hd).trans hh

/-- Relative tracking by the observed frame and integer data only.
The density of off-diagonal errors plays no role on the good set. -/
theorem rounded_fit (I : Type*) [Fintype I] [LinearOrder I] (b : ℝ) (hb : 1 ≤ b) :
    ∃ K : ℝ, ∀ P U V : Basis I, Bound U.val b → Bound (U⁻¹).val b →
      Upper (V⁻¹*P*U : Basis I).val → Rows (V⁻¹*P*U) b →
      Fits K (V * scales (tags (V⁻¹*P*U))) P := by
  let d := Fintype.card I
  let c := b * exp 1
  refine ⟨max (d*(c*b)) (d*(b*(d.factorial*c^d))),?_⟩
  intro P U V hu hu' h hr
  let T := V⁻¹*P*U
  have ht : (V * scales (tags T))⁻¹ * P = rounded T * U⁻¹ := by
    unfold rounded
    rw [_root_.mul_inv_rev,show T = V⁻¹*P*U from rfl]
    simp only [mul_assoc,mul_inv_cancel,mul_one]
  have ht' : P⁻¹ * (V * scales (tags T)) = U * (rounded T)⁻¹ := by
    simpa only [_root_.mul_inv_rev,_root_.inv_inv] using congrArg Inv.inv ht
  have hl : Bound (rounded T).val c := rounded_bound hb h hr
  have hp : 1 ≤ c := one_le_mul_of_one_le_of_one_le hb (one_le_exp_iff.mpr zero_le_one)
  have hk := cof_bound hp hl (rounded_det h)
  change Fits _ (V * scales (tags T)) _
  rw [Fits,ht,ht',Units.val_mul,Units.val_mul]
  exact ⟨fun i j => (hl.mul hu' i j).trans (le_max_left _ _),
    fun i j => (hu.mul hk i j).trans (le_max_right _ _)⟩

end Bridge

section Tight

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
/-- Even if no diagonal rate exists, the error of the integral
diagonal model is tight, in both directions simultaneously. -/
theorem Adapted.tight (h : Adapted p P F) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T) :
    Controlled (iid p) (fun b n w =>
      Fits b (F w * scales (tags (triangle P F n w))) (P n (takeWord n w))) := by
  apply ((h.frames.both (h.rows hT ht)).both (Controlled.of_ae h.triangular)).lift
  intro b hb
  obtain ⟨K,hk⟩ := rounded_fit I b hb
  refine ⟨K,?_⟩
  rintro n w ⟨⟨⟨_,_,hu,hu'⟩,hr⟩,hd⟩ c hc
  exact (hk _ _ _ hu hu' hd hr).weaken hc

theorem concatenate {a b : ℝ} {U V W : Basis I} (h : Fits a U V) (g : Fits b V W) :
    Fits (Fintype.card I * (a*b)) U W := by
  refine ⟨h.1.chain g.1,?_⟩
  rw [mul_comm a b]
  exact g.2.chain h.2

theorem index_bound {P V : Basis I} {t : I → ℤ} {b c : ℝ}
    (hp : Fits b 1 P) (hv : Fits c 1 V) (ht : Fits c (V * scales t) P) (i : I) :
    exp |(t i:ℝ)| ≤ (Fintype.card I * c)^2*b := by
  have h := concatenate (concatenate hv.symm hp) ht.symm
  have he : (Fintype.card I:ℝ)*(Fintype.card I*(c*b)*c) = (Fintype.card I*c)^2*b := by ring
  rw [he,Fits,inv_mul_cancel_left,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] at h
  rcases le_total 0 (t i : ℝ) with h₁|h₁
  · rw [abs_of_nonneg h₁]
    simpa [scales,stretch,abs_of_pos (exp_pos _)] using h.1 i i
  rw [abs_of_nonpos h₁]
  simpa [scales,stretch,abs_of_pos (exp_pos _)] using h.2 i i

end Tight

section Budget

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
/-- Only the logarithm of the matrix size has to be subexponential in
probability. This is a condition on the label budget, not on the fit. -/
def Budget (p : Measure A) [IsProbabilityMeasure p] (P : ∀ n, (Fin n → A) → Basis I) : Prop :=
  ∀ ε : ℝ, 0 < ε → Likely (iid p) (fun n w =>
    Fits (exp (exp (n*ε))) 1 (P n (takeWord n w)))

theorem budget_absorb {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * exp (exp (n*(ε/2))) ≤ exp (exp (n*ε)) := by
  filter_upwards [grows (half_pos hε) 2,grows (half_pos hε) K] with n hn hk
  set a := exp (n*(ε/2))
  have he : exp (n*ε) = a*a := by unfold a; rw [← exp_add]; congr 1; ring
  have hh : K ≤ exp a := hk.trans (by linarith [add_one_le_exp a])
  refine (mul_le_mul_of_nonneg_right hh (exp_pos a).le).trans ?_
  rw [← exp_add,he,exp_le_exp]
  nlinarith

theorem Adapted.tracking {Y : Type*} {v : (ℕ → A) → Y} {R : Y → Basis I}
    (h : Adapted p P F) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hf : ∀ᵐ w ∂iid p, F w = R (v w)) (hb : Budget p P) :
    Tracked (iid p) v (fun n => P n ∘ takeWord n) := by
  intro ε σ hε hσ
  have hfit := ((h.tight hT ht).both h.frames).both
    (Controlled.of_ae (r := fun _ w => F w = R (v w)) (fun _ => hf))
  obtain ⟨b,_,hg⟩ := hfit _ (half_pos hσ)
  filter_upwards [hb _ (half_pos hε) _ (half_pos hσ),grows hε b,
    budget_absorb hε ((Fintype.card I * b)^2)] with n hn he ha
  obtain ⟨U,hU,hu,hx⟩ := hg n
  obtain ⟨V,hV,hv,hy⟩ := hn
  refine ⟨U ∩ V,fun w => tags (triangle P F n w),fun y j => R y * scales j,
    hU.inter hV,?_,?_⟩
  · rw [compl_inter]
    exact (measureReal_union_le _ _).trans (by linarith)
  intro w hw
  obtain ⟨⟨hm,ho,ho',_,_⟩,hr⟩ := hx w hw.1 b le_rfl
  have hV' : Fits b 1 (F w) := by simpa [Fits] using And.intro ho ho'
  dsimp only [Function.comp_apply]
  rw [← hr]
  exact ⟨fun i => exp_le_exp.mp ((index_bound (hy w hw.2) hV' hm i).trans ha),hm.weaken he⟩

end Budget

end LocalTest.Masked.Typical
end
