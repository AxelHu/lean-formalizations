import EntropyPolygon
import Mathlib.Tactic.Ring
import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-! ### GraphMove -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

variable {ι : Type*} [Fintype ι]

def charge (w D : ι → ℝ) (C : ι → ι → ℝ) : ℝ :=
  (∑ i, w i * D i) + ∑ i, w i * ∑ j, w j * C i j

lemma charge_mono {w C₀ : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {C K : ι → ι → ℝ} (h : ∀ i j, 0 < w i → 0 < w j → C i j ≤ K i j) :
    charge w C₀ C ≤ charge w C₀ K := by
  unfold charge
  apply add_le_add_right
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases (hw i).eq_or_lt with hi | hi
  · simp [← hi]
  apply mul_le_mul_of_nonneg_left _ hi.le
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases (hw j).eq_or_lt with hj | hj
  · simp [← hj]
  exact mul_le_mul_of_nonneg_left (h i j hi hj) hj.le

variable [DecidableEq ι]

lemma move_charge (w D : ι → ℝ) (C : ι → ι → ℝ) (a b : ι)
    (h : C a a - C a b = C b a - C b b) :
    ∃ s : ℝ, ∀ t : ℝ, charge (move w a b t) D C = charge w D C + t * s := by
  let f := fun i ↦ ∑ j, w j * C i j
  let g := fun i ↦ C i a - C i b
  refine ⟨(D a - D b) + (f a - f b) + ∑ i, w i * g i, fun t ↦ ?_⟩
  have he : (∑ i, move w a b t i * ∑ j, move w a b t j * C i j) =
      (∑ i, move w a b t i * f i) + t * ∑ i, move w a b t i * g i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [move_apply w (C i)]
    unfold f g
    ring
  unfold charge
  rw [he, move_apply w D, move_apply w f, move_apply w g, show g a = g b from h]
  unfold f
  ring

lemma smaller_support {w : ι → ℝ} {a b : ι} (hab : a ≠ b)
    (ha : 0 < w a) (hb : 0 < w b) {t : ℝ} (ht : t = -w a ∨ t = w b) :
    (Finset.univ.filter (fun i ↦ 0 < move w a b t i)).card <
      (Finset.univ.filter (fun i ↦ 0 < w i)).card := by
  apply Finset.card_lt_card
  constructor
  · intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i,?_⟩
    by_cases hx : i = a
    · exact hx.symm ▸ ha
    by_cases hy : i = b
    · exact hy.symm ▸ hb
    simpa [move,hx,hy] using (Finset.mem_filter.mp hi).2
  · intro h
    rcases ht with rfl|rfl
    · have hi := h (Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩)
      simp [move,hab] at hi
    · have hi := h (Finset.mem_filter.mpr ⟨Finset.mem_univ b,hb⟩)
      simp [move,hab.symm] at hi

end FlagRecovery.Polygon
end

/-! ### GraphTransfer -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

variable {ι : Type*} [Fintype ι]

/-- Transfer along an edge. Only the values on the diminished
support enter the final comparison with the uncapped matrix. -/
theorem uncapped {A B : ℝ} (D : ι → ℝ) (K : ι → ι → ℝ)
    (hdiag : ∀ i, K i i = B) (hs : ∀ i j, K i j = K j i)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → A ≤ charge w D K)
    {w : ι → ℝ} (hp : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    A ≤ charge w D (fun i j ↦ min B (K i j)) := by
  classical
  let C := fun i j ↦ min B (K i j)
  let sz := fun v : ι → ℝ ↦ (Finset.univ.filter (fun i ↦ 0 < v i)).card
  suffices ∀ n : ℕ, ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i) = 1 →
      sz v < n → A ≤ charge v D C from this (sz w + 1) w hp ht (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro v _ _ hlt; exact (Nat.not_lt_zero _ hlt).elim
  | succ n ih =>
    intro v hv hsum hlt
    by_cases good : ∀ i j, 0 < v i → 0 < v j → K i j ≤ B
    · apply (h v hv hsum).trans
      apply charge_mono hv
      intro i j hi hj
      exact le_min (good i j hi hj) le_rfl
    push Not at good
    obtain ⟨a,b,ha,hb,he⟩ := good
    have hab : a ≠ b := by
      rintro rfl
      exact he.ne (hdiag a).symm
    have e : C a a - C a b = C b a - C b b := by
      simp only [C, hdiag, hs b a, min_self, min_eq_left he.le]
    obtain ⟨s,hslope⟩ := move_charge v D C a b e
    obtain ⟨t, hu, hv', hw, hc⟩ : ∃ t : ℝ, 0 ≤ v a+t ∧ 0 ≤ v b-t ∧
        (t = -v a ∨ t = v b) ∧ t*s ≤ 0 := by
      rcases le_total 0 s with hss|hss
      · exact ⟨-v a, by linarith, by linarith, Or.inl rfl,
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hss⟩
      exact ⟨v b, by linarith, by linarith, Or.inr rfl,
        mul_nonpos_of_nonneg_of_nonpos hb.le hss⟩
    have hsz : sz (move v a b t) < sz v := smaller_support hab ha hb hw
    have aux := ih _ (move_positive hv hab hu hv') ((move_total v a b t).trans hsum)
      (hsz.trans_le (Nat.lt_succ_iff.mp hlt))
    rw [hslope] at aux
    exact aux.trans (add_le_of_nonpos_right hc)

end FlagRecovery.Polygon
end

/-! ### RowLog -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

/-- A finite penalty. The normalization parameter is the empirical sample size. -/
def penalty (N : ℝ) : ℝ := N ^ 2 * (log (N ^ 2)) ^ 2

lemma penalty_nonneg (N : ℝ) : 0 ≤ penalty N := by
  unfold penalty
  positivity

lemma log_tangent {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    negMulLog x + x ≤ 1/u + log u * x := by
  rcases hx.eq_or_lt with rfl | hp
  · simp only [negMulLog_zero, add_zero, mul_zero]
    positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hu hp))
  rw [log_inv, log_mul hu.ne' hp.ne'] at h
  have e := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hp.ne'] at e
  unfold negMulLog
  linarith only [e, one_div u]

lemma off_tangent {N x m : ℝ} (hN : 0 < N) (hx : 0 ≤ x) (hm : x ≤ m) :
    negMulLog x + x ≤ 2/N^2 + penalty N * (x*m) := by
  let t := log (N^2)
  have hN' : 0 < N^2 := by positivity
  have he : t * x ≤ 1/N^2 + N^2 * t^2 * (x*m) := by
    have h : 0 ≤ N^2*t^2*(x*m-x*x) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hm hx))
    apply (mul_le_mul_iff_right₀ hN').mp
    rw [mul_add, mul_div_cancel₀ _ hN'.ne']
    nlinarith only [sq_nonneg (N^2*t*x-1/2), mul_nonneg hN'.le h]
  unfold penalty
  unfold t at he
  rw [show 2/N^2 = 1/N^2 + 1/N^2 by ring]
  linarith only [he, log_tangent hN' hx]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def off (z : ι → ℝ) (i j : ι) : ℝ :=
  if i = j then 0 else z i * z j

/-- Charge the largest posterior coordinate to the reference mass.
Charge every other coordinate to its product with that one. -/
lemma row_estimate (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    (N : ℝ) (hN : 0 < N) (hc : (Fintype.card ι : ℝ) = N) :
    ∑ i, (negMulLog (z i) + z i) ≤
       1 + 2/N + penalty N * ∑ i, ∑ j, off z i j := by
  have hne : 0 < Fintype.card ι := by exact_mod_cast (hc.symm ▸ hN : (0:ℝ) < Fintype.card ι)
  haveI : Nonempty ι := Fintype.card_pos_iff.mp hne
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  have hs (i : ι) : negMulLog (z i) + z i ≤
      (if i = j then (1 : ℝ) else 0) + 2/N^2 + penalty N * ∑ k, off z i k := by
    have hp (k : ι) (_ : k ∈ Finset.univ) : 0 ≤ off z i k := by
      unfold off
      split
      · exact le_rfl
      exact mul_nonneg (hz i) (hz k)
    by_cases e : i = j
    · rw [if_pos e]
      have ha : negMulLog (z i) + z i ≤ 1 := by
        simpa using log_tangent zero_lt_one (hz i)
      exact ha.trans <| le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (by positivity)) (mul_nonneg (penalty_nonneg _)
          (Finset.sum_nonneg hp))
    · rw [if_neg e, zero_add]
      refine (off_tangent hN (hz i) (hj i (Finset.mem_univ i))).trans ?_
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ (penalty_nonneg _)
      simpa [off, e] using Finset.single_le_sum hp (Finset.mem_univ j)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hs i
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, ← Finset.mul_sum] at hsum
  rw [show N * (2/N^2) = 2/N by field_simp] at hsum
  simpa only [Finset.sum_add_distrib] using hsum

end FlagRecovery.Polygon
end

/-! ### PosteriorPlane -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

/-- A family of affine lower bounds in the success and error
probabilities, certified on nonnegative finite vectors. -/
structure Plane where
  A : ℝ
  B : ℝ
  L : ℝ → ℝ
  nonneg : 0 ≤ B
  slope_nonneg : ∀ x, 0 ≤ L x
  row : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℝ},
    0 < N → (Fintype.card ι : ℝ) = N →
    ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    ∃ u : ι → ℝ, ∀ r : ι → ℝ, (∀ i, 0 ≤ r i) →
      ∑ i, w i * (negMulLog (r i) + r i * u i) ≤
        (∑ i, w i * u i) + B * (∑ i, w i^2) - A + 2/N +
          L N * ∑ i, ∑ j, off (fun i ↦ w i * r i) i j

/-- Support from a finite number of independent samples. -/
def empirical (P : Price) : Plane where
  A := P.A
  B := P.B
  L := penalty
  nonneg := P.nonneg
  slope_nonneg := penalty_nonneg
  row := by
    intro ι _ _ N hN hc w hp hs
    let u := fun i ↦ 1 - log (w i)
    refine ⟨u,fun r hr ↦ ?_⟩
    have he : (∑ i, w i * (negMulLog (r i) + r i * u i)) =
        ∑ i, (negMulLog (w i * r i) + w i * r i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [negMulLog_mul]
      simp only [u, negMulLog]
      ring
    have hu : (∑ i, w i * u i) = 1 + ∑ i, negMulLog (w i) := by
      conv_rhs => lhs; rw [←hs]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [negMulLog, u]
      ring
    have hrow := row_estimate (fun i ↦ w i * r i)
      (fun i ↦ mul_nonneg (hp i) (hr i)) N hN hc
    rw [he,hu]
    linarith only [entropy_collision P hp hs,hrow]

end FlagRecovery.Polygon
end

/-! ### RowIntegral -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory

variable {ι : Type} {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

/-- The requirements on rows hold simultaneously for almost every
finite independent list of output samples. Diagonal products need
not be integrable. -/
structure Densities (ν : Measure S) (r : ι → S → ℝ) : Prop where
  positive : ∀ i s, 0 ≤ r i s
  finite : ∀ i, Integrable (r i) ν
  mass : ∀ i, (∫ s, r i s ∂ν) = 1
  cost : ∀ i, Integrable (fun s ↦ negMulLog (r i s)) ν
  pairs : ∀ i j, i ≠ j → Integrable (fun s ↦ r i s * r j s) ν

def loss (ν : Measure S) (r : S → ℝ) : ℝ := -(∫ s, negMulLog (r s) ∂ν)

variable {r : ι → S → ℝ} [DecidableEq ι]

def overlap (ν : Measure S) (r : ι → S → ℝ) (i j : ι) : ℝ :=
  if i = j then 0 else ∫ s, r i s * r j s ∂ν

omit [IsProbabilityMeasure ν] [DecidableEq ι] in
lemma Densities.left (D : Densities ν r) (w u : ι → ℝ) (i : ι) :
    Integrable (fun s ↦ w i * (negMulLog (r i s)+r i s*u i)) ν ∧
    (∫ s, w i * (negMulLog (r i s)+r i s*u i) ∂ν) =
      w i * u i - w i * loss ν (r i) := by
  have hf := (D.finite i).mul_const (u i)
  refine ⟨((D.cost i).add hf).const_mul (w i),?_⟩
  rw [integral_const_mul, integral_add (D.cost i) hf, integral_mul_const, D.mass i, loss]
  ring

omit [IsProbabilityMeasure ν] in
lemma Densities.right (D : Densities ν r) (w : ι → ℝ) (i j : ι) :
    Integrable (fun s ↦ off (fun k ↦ w k*r k s) i j) ν ∧
    (∫ s, off (fun k ↦ w k*r k s) i j ∂ν) = w i * (w j * overlap ν r i j) := by
  by_cases h : i = j
  · simp [off, overlap, h]
  simp only [off, overlap, if_neg h, mul_mul_mul_comm (w i) _ (w j)]
  refine ⟨(D.pairs i j h).const_mul _,?_⟩
  rw [integral_const_mul, mul_assoc]

variable [Fintype ι]

lemma Densities.aggregate (D : Densities ν r) (P : Plane) (w : ι → ℝ)
    (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {N : ℝ} (hN : 0 < N)
    (hc : (Fintype.card ι : ℝ) = N) :
    P.A - 2/N ≤ (∑ i, w i * loss ν (r i)) + P.B * (∑ i, w i^2) +
      P.L N * ∑ i, w i * ∑ j, w j * overlap ν r i j := by
  obtain ⟨u,hsupp⟩ := P.row hN hc w hp hs
  let f := fun i s ↦ w i * (negMulLog (r i s)+r i s*u i)
  let g := fun i j s ↦ off (fun k ↦ w k*r k s) i j
  have hf : ∀ i ∈ Finset.univ, Integrable (f i) ν := fun i _ ↦ (D.left w u i).1
  have hg : ∀ i, ∀ j ∈ Finset.univ, Integrable (g i j) ν :=
    fun i j _ ↦ (D.right w i j).1
  have hg' : ∀ i ∈ Finset.univ, Integrable (fun s ↦ ∑ j, g i j s) ν :=
    fun i _ ↦ integrable_finset_sum _ (hg i)
  have eq (i : ι) : (∫ s, ∑ j, g i j s ∂ν) = w i * ∑ j, w j * overlap ν r i j := by
    rw [integral_finset_sum _ (hg i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (D.right w i j).2
  have lef (i : ι) : (∫ s, f i s ∂ν) = w i * u i - w i * loss ν (r i) :=
    (D.left w u i).2
  have hl := integrable_const ((∑ i, w i * u i) + P.B * (∑ i, w i^2) - P.A + 2/N) (μ := ν)
  have hr := (integrable_finset_sum _ hg').const_mul (P.L N)
  have h := integral_mono (integrable_finset_sum _ hf) (hl.add hr)
    (fun s ↦ hsupp (fun i ↦ r i s) (fun i ↦ D.positive i s))
  simp only [Pi.add_apply] at h
  rw [integral_finset_sum _ hf, integral_add hl hr, integral_const_mul,
    integral_finset_sum _ hg', integral_const] at h
  simp only [lef, eq, Finset.sum_sub_distrib,
    probReal_univ, one_smul] at h
  linarith

end FlagRecovery.Polygon
end

/-! ### RowCharge -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory

variable {ι : Type} {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

/- The normalized list comparison tolerates arbitrary asymmetric
test probabilities. The diagonal is charged once per sample. -/
variable [Fintype ι] [DecidableEq ι] {r : ι → S → ℝ}

def diagPay (P : Plane) (N : ℝ) (ν : Measure S) (r : ι → S → ℝ) (i j : ι) : ℝ :=
  (if i = j then P.B else 0) + P.L N * overlap ν r i j

omit [IsProbabilityMeasure ν] in
lemma diag_charge (w : ι → ℝ) (P : Plane) (N : ℝ) (ν : Measure S) (r : ι → S → ℝ) :
    charge w (fun i ↦ loss ν (r i)) (diagPay P N ν r) =
      (∑ i, w i * loss ν (r i)) + P.B * ∑ i, w i^2 +
           P.L N * ∑ i, w i * ∑ j, w j * overlap ν r i j := by
  have e (i : ι) : (w i * ∑ j, w j * diagPay P N ν r i j) =
      P.B * w i ^ 2 + P.L N * (w i * ∑ j, w j * overlap ν r i j) := by
    simp only [diagPay, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl
      (show ∀ j ∈ Finset.univ, w j * (P.L N * overlap ν r i j) =
         P.L N * (w j * overlap ν r i j) from fun _ _ ↦ by ring), ← Finset.mul_sum]
    ring
  simp only [charge, e, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]

lemma Densities.charge_bound (D : Densities ν r) (P : Plane) {N : ℝ}
    (hN : 0 < N) (hc : (Fintype.card ι : ℝ) = N) (w : ι → ℝ)
    (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    P.A - 2/N ≤ charge w (fun i ↦ loss ν (r i)) (diagPay P N ν r) := by
  rw [diag_charge]
  exact D.aggregate P w hp hs hN hc

def pairFee (P : Plane) (N : ℝ) (ν : Measure S) (c : ℝ) (r s : S → ℝ) : ℝ :=
  P.B * c + P.L N * ((1-c) * ∫ u, r u * s u ∂ν)

/-- Except on the diagonal the fee is a convex combination. -/
theorem Densities.bound (D : Densities ν r) (P : Plane) {N : ℝ}
    (hN : 0 < N) (hc : (Fintype.card ι : ℝ) = N) (w : ι → ℝ)
    (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (c : ι → ι → ℝ) (hl : ∀ i j, c i j ∈ Icc 0 1) :
    P.A - 2/N ≤ charge w (fun i ↦ loss ν (r i))
      (fun i j ↦ if i = j then P.B else pairFee P N ν (c i j) (r i) (r j)) := by
  have hdiag : ∀ i, diagPay P N ν r i i = P.B := by simp [diagPay,overlap]
  have hsym : ∀ i j, diagPay P N ν r i j = diagPay P N ν r j i := by
    intro i j
    by_cases e : i = j
    · rw [e]
    simp only [diagPay, overlap, if_neg e, if_neg (Ne.symm e), mul_comm (r i _) (r j _)]
  apply (uncapped _ _ hdiag hsym (D.charge_bound P hN hc) hp hs).trans
  apply charge_mono hp
  intro i j _ _
  split
  · exact min_le_left _ _
  next e =>
    simp only [diagPay, overlap, if_neg e, zero_add, pairFee]
    generalize (∫ u, r i u * r j u ∂ν) = x
    rcases le_total P.B (P.L N * x) with h|h
    · rw [min_eq_left h]
      nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hl i j).2)]
    rw [min_eq_right h]
    nlinarith only [mul_le_mul_of_nonneg_right h (hl i j).1]

end FlagRecovery.Polygon
end
