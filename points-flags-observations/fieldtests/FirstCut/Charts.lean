import FirstCut.Grid
import FirstCut.Rates

/-! # One-word checks at the prescribed scales -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery

section ListRate

namespace Rates

variable {k t : ℕ} (p : Rates k)

/-- The constants in the list size are paid once, with no loss in the
limiting exponent. The sides need not be ordered. -/
theorem grid_room (d : ℕ) (a : Block t) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ≤ p.boxes) {η β : ℝ} (hβ : 0 ≤ β) (he : t * β < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (q : ℝ) (w : Block t), 0 < q → (∀ i, 0 ≤ w i) →
      (∀ i, w i / q ≤ exp ((a i + β)*n)) →
      ENNReal.ofReal (gridCost d q w) ≤ (p.scales η n).count := by
  have hh := tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr he))
  filter_upwards [hh.eventually (eventually_ge_atTop ((7:ℝ)^t * 9^d))] with n hn
  intro q w hq hw hb
  apply ENNReal.ofReal_le_ofReal
  change gridCost d q w ≤ exp ((p.boxes + η) * n)
  have hp : (∏ i, (2 * (w i / q) + 5)) ≤ ∏ i, (7 * exp ((a i + β)*n)) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro i _
      have := hw i
      positivity
    intro i _
    have h := one_le_exp_iff.mpr (mul_nonneg (add_nonneg (ha i) hβ) (Nat.cast_nonneg n))
    linarith only [h,hb i]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← exp_sum,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hp
  change (7:ℝ)^t * 9^d ≤ exp ((η - t * β) * n) at hn
  unfold gridCost
  apply le_trans (mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ 9 ^ d))
  rw [mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right hn (exp_pos _).le)
  rw [← exp_add,exp_le_exp,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
  linarith only [hs]

end Rates

end ListRate

section RowNorm

open Matrix

variable {k : ℕ}

/-- Uniform bound in the product sup norm, with no dimension factor. -/
lemma row (u x : Block k) : |u ⬝ᵥ x| ≤ (∑ i, |u i|) * ‖x‖ := by
  rw [Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  have hi := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at hi
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

namespace Rates

variable (p : Rates k)

/-- Single-word row bounds give the perturbation estimate even for
the difference of two unrelated slopes. -/
theorem perturb (hu : p.u ≤ p.t) (η : ℝ) (n : ℕ)
    {A : Square k} {u v : Block k}
    (ha : ∀ i, ∑ j, |A i j| ≤ exp ((-p.c+η)*n))
    (hb : 2*(∑ i, |u i|) ≤ exp (η*n)) (hc : 2*(∑ i, |v i|) ≤ exp (η*n))
    (x : Block k) (hx : ‖x‖ < (p.scales η n).radius) :
    ‖A *ᵥ x‖ < (p.scales η n).diameter ∧
    |(p.scales η n).gain * ((u-v) ⬝ᵥ (A *ᵥ x))| < (p.scales η n).diameter := by
  have norm : ‖A *ᵥ x‖ < exp (-p.t*n) := by
    rw [pi_norm_lt_iff (exp_pos _)]
    intro i
    rw [Real.norm_eq_abs]
    apply lt_of_le_of_lt (row (A i) x)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _))
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hx (exp_pos _))
    simp only [scales,← exp_add]
    congr 1
    ring
  refine ⟨lt_of_lt_of_le norm (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hu) (Nat.cast_nonneg n))),?_⟩
  have hsub : ∑ i, |(u-v) i| ≤ exp (η*n) := by
    apply le_trans (Finset.sum_le_sum (fun i _ ↦ abs_sub (u i) (v i)))
    rw [Finset.sum_add_distrib]
    linarith only [hb,hc]
  rw [abs_mul,abs_of_pos (p.scales η n).stretch]
  have h1 := (row (u-v) (A *ᵥ x)).trans
    (mul_le_mul_of_nonneg_right hsub (norm_nonneg _))
  have h2 := h1.trans_lt (mul_lt_mul_of_pos_left norm (exp_pos _))
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left h2 (p.scales η n).stretch)
  simp only [scales,← exp_add]
  congr 1
  ring

end Rates

end RowNorm

section Chart

open Module Matrix
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {k : ℕ} {Ω B W : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {j : Fin k}
    {d : Ω → ℝ} {δ : ℝ}

variable {m : ℕ} {u : B → Block m}

namespace Survey
variable (P : Survey k Ω B W (Address m))

variable {p : Rates k} {n : ℕ} {η : ℝ}

theorem geometry_of_rows (hu : p.u ≤ p.t)
    (hp : P.sizes = p.scales η n)
    (he : P.label = index P.sizes.diameter ∘ u)
    (hh : ∀ x y, ‖P.head x - P.head y‖ ≤ dist (u x) (u y))
    (hf : ∀ x ∈ P.good, ∀ y ∈ P.good, P.word x = P.word y →
      P.head (b x) - P.head (b y) = P.linear (P.word x) *ᵥ (P.input x - P.input y))
    (ht : ∀ z a, (z,a) ∈ P.compatible →
      near P.sizes.width (P.slope a) (P.intercept a) (P.head z) (P.target z))
    (hd : ∀ z a, (z,a) ∈ P.compatible → P.sizes.det ≤ |(P.linear a).det|)
    (ha : ∀ z a, (z,a) ∈ P.compatible → ∀ i, ∑ j, |P.linear a i j| ≤ exp ((-p.c+η)*n))
    (hs : ∀ z a, (z,a) ∈ P.compatible → 2 * (∑ i, |P.slope a i|) ≤ exp (η*n)) :
    P.Geometry b := by
  refine ⟨?_,hf,ht,hd,?_⟩
  · intro x y h
    rw [he] at h
    exact (hh x y).trans (same_address P.sizes.output h).le
  intro z a w h h'
  rw [hp]
  exact p.perturb hu η n (ha z a h) (hs z a h) (hs z w h')

variable (p : Rates k)

/-- Every chart is specified by k scaled coordinates. The remaining
coordinates can be incorporated in an error of one cell. -/
theorem lists_of_charts (m : ℕ) (a : Block k) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ≤ p.boxes) {β : ℝ} (hb : 0 ≤ β) (he : k * β < η) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Survey k Ω B W (Address m), Q.sizes = p.scales η n →
      ∀ v : B → Block m, (∀ w, ∃ (q : ℝ) (s : Block k) (f : Block k → Block m),
        0 < q ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, s i / q ≤ exp ((a i + β)*n)) ∧
        (∀ x y, dist x y < q → dist (f x) (f y) ≤ Q.sizes.diameter) ∧
        ∀ z, (z,w) ∈ Q.compatible →
          ∃ x, (∀ i, |x i| ≤ s i) ∧ dist (v z) (f x) ≤ Q.sizes.diameter) →
      Q.ListedBy v := by
  filter_upwards [p.grid_room m a ha hs hb he] with n hn
  intro Q hQ v hv w
  obtain ⟨q,s,f,hq,hw,hl,hm,hf⟩ := hv w
  refine ⟨k,q,s,f,hq,hw,?_,hm,hf⟩
  rw [hQ]
  exact hn q s hq hw hl

end Survey

end Chart

end LocalTest.Masked.FirstCut
end
