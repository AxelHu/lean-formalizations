import Sensitivity.Grid
import Mathlib.MeasureTheory.Function.Floor

/-! # Sublinear information from tight block deletion errors -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Sensitivity

section Toll

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
theorem tune_toll (I : Type*) [Fintype I] {H δ : ℝ} (hh : 0 ≤ H) (hδ : 0 < δ) :
    ∃ (m : ℕ) (σ : ℝ), 0 < m ∧ 0 < σ ∧ toll I H σ m ≤ m * (δ/2) := by
  let C := 2 * (Fintype.card I * log 3 + 2) + ListCost.overhead 1
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (C / (δ/4)))
  have h₁ := (max_lt_iff.mp hm).1
  have h₂ := (div_lt_iff₀ (by positivity : 0 < δ/4)).mp (max_lt_iff.mp hm).2
  let σ := δ / (8*(H+1))
  have hσ : 0 < σ := by unfold σ; positivity
  have hr : σ * (8*(H+1)) = δ := div_mul_cancel₀ _ (by positivity)
  have hs : 2 * (σ*H) ≤ δ / 4 := by linarith
  have hm' : 0 < m := by exact_mod_cast h₁
  refine ⟨m,σ,hm',hσ,?_⟩
  unfold toll
  unfold C at h₂
  linarith [mul_le_mul_of_nonneg_left hs h₁.le]

theorem tally {m n : ℕ} {a δ : ℝ} (hm : 0 < m) (hn : m ≤ n)
    (hd : 0 ≤ δ) (ha : a ≤ m * (δ/2)) :
    n ≤ (n/m+1)*m ∧ (n/m+1) • ENNReal.ofReal a ≤ n • ENNReal.ofReal δ := by
  have h₁ : n/m*m ≤ n := Nat.div_mul_le_self _ _
  have h₂ : n/m*m + m ≤ 2*n := by omega
  refine ⟨?_,?_⟩
  · rw [Nat.succ_mul]
    have he := Nat.div_add_mod n m
    have hl := Nat.mod_lt n hm
    rw [mul_comm m] at he
    omega
  have he : (↑(n/m+1) : ℝ)*m ≤ 2*(n:ℝ) := by
    exact_mod_cast (show (n/m+1)*m ≤ 2*n by rw [Nat.succ_mul]; exact h₂)
  rw [← ENNReal.ofReal_nsmul,← ENNReal.ofReal_nsmul,nsmul_eq_mul,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans
    (by linarith [mul_le_mul_of_nonneg_right he hd])

end Toll

section Rate

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
variable {E : Set A} {x : A} {H : ℝ}
variable {I : Type*} [Fintype I] {Z : ∀ n, (Fin n → A) → I → ℝ}
    {R σ : ℝ} {m : ℕ} {e : (I → ℤ) → ℕ}
/-- Any sufficiently coarse fixed grid has asymptotically small
entropy per letter, given the finite mask. The mesh is uniform in n. -/
theorem Stable.coarse {δ : ℝ} (h : Stable p Z) (hf : E.Finite) (hx : x ∈ E)
    (hδ : 0 < δ) (e : (I → ℤ) → ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in atTop, Measurable (e ∘ grid R ∘ Z n) →
      entropy (iid p) (maskWord (blank E x) n) ((e ∘ grid R ∘ Z n) ∘ takeWord n)
        ≤ n • ENNReal.ofReal δ := by
  obtain ⟨H,hH⟩ := prices hf
  obtain ⟨m,σ,hm,hσ,hq⟩ := tune_toll I hH.cost hδ
  obtain ⟨R,hR,hb⟩ := h m σ hσ
  refine ⟨R,hR,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn hd
  obtain ⟨hn',hp⟩ := tally hm hn hδ.le hq
  apply le_trans _ hp
  exact tensor (measurable_blank hf x) hd hn'
    (fun _ _ hi hk => hb.one (zero_lt_one.trans_le hR) hσ.le hH hx hd hi hk)

end Rate

section Charge

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {Ω C D P Q X Y U V : Type*} [MeasurableSpace Ω] {r : Measure Ω} [IsProbabilityMeasure r]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace P] [StandardBorelSpace P] [Nonempty P]
    [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    {c : Ω → C} {d : Ω → D} {a : Ω → P} {b : Ω → Q}
    {x : Ω → X} {y : Ω → Y} {u : Ω → U} {v : Ω → V}
theorem spend (r : Measure Ω) [IsProbabilityMeasure r]
    (hc : Measurable c) (hd : Measurable d) (ha : Measurable a) :
    entropy r c d ≤ entropy r c a + entropy r (fun w => (c w,a w)) d := by
  rw [entropy_refine hc ha hd]
  apply add_le_add_left
  rw [entropy_refine hc hd ha,swap_cost hc ha hd]
  exact le_self_add

theorem both_fees {n : ℕ} {δ : ℝ} {a b : ℝ≥0∞}
    (ha : a ≤ n • ENNReal.ofReal (δ/2)) (hb : b ≤ n • ENNReal.ofReal (δ/2)) :
    a + b ≤ n • ENNReal.ofReal δ := by
  apply (add_le_add ha hb).trans
  rw [← smul_add]
  apply le_of_eq
  congr 1
  by_cases h : 0 ≤ δ
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  rw [ENNReal.ofReal_of_nonpos (by linarith : δ ≤ 0),
    ENNReal.ofReal_of_nonpos (by linarith : δ/2 ≤ 0),add_zero]

theorem fixed_fee {b δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal b ≤ n • ENNReal.ofReal δ := by
  filter_upwards [eventually_ge_atTop ⌈b/δ⌉₊] with n hn
  rw [← ENNReal.ofReal_nsmul,nsmul_eq_mul]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hδ).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)))

end Charge

section Refine

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
theorem finer {R : ℝ} (hR : 0 < R) (u : ℝ) :
    ∃ j : Fin (⌈R⌉₊+1), ⌊(↑⌊u/R⌋ : ℝ)*R⌋ + (j.val:ℤ) = ⌊u⌋ := by
  have hl := Int.floor_mono ((le_div_iff₀ hR).mp (Int.floor_le (u/R)))
  have hu := (div_lt_iff₀ hR).mp (Int.lt_floor_add_one (u/R))
  have he := Int.lt_floor_add_one ((↑⌊u/R⌋ : ℝ)*R)
  have hh : (↑⌊u⌋ : ℝ) < (↑⌊(↑⌊u/R⌋ : ℝ)*R⌋ : ℝ) + ⌈R⌉₊ + 1 := by
    linarith [Int.floor_le u,Nat.le_ceil R]
  have hj : ⌊u⌋ < ⌊(↑⌊u/R⌋ : ℝ)*R⌋ + (⌈R⌉₊:ℤ) + 1 := by exact_mod_cast hh
  exact ⟨⟨(⌊u⌋ - ⌊(↑⌊u/R⌋ : ℝ)*R⌋).toNat,by omega⟩,by dsimp; omega⟩

theorem refine_grid {I Ω : Type*} [Fintype I] {R : ℝ} (hR : 0 < R)
    {e : (I → ℤ) → ℕ} (he : Function.Injective e) (z : Ω → I → ℝ) :
    Short univ (e ∘ grid 1 ∘ z) (e ∘ grid R ∘ z)
      (Fintype.card I * (⌈R⌉₊+1:ℝ)) := by
  classical
  refine image_list (alphabet (A := I) (B := Fin (⌈R⌉₊+1)) (q := ⌈R⌉₊+1) ?_) ?_
  · rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    linarith [add_one_le_exp (⌈R⌉₊ + 1)]
  intro y
  refine ⟨fun a => e (fun i => ⌊(↑(Function.invFun e y i) : ℝ)*R⌋ + ((a i).val:ℤ)),?_⟩
  intro w _ hw
  subst y
  simp only [Function.comp_apply,Function.leftInverse_invFun he _]
  choose a ha using fun i => finer hR (z w i)
  refine ⟨a,congrArg e (funext fun i => ?_)⟩
  simp only [grid,div_one]
  exact ha i

theorem measurable_code {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {z : Ω → I → ℝ} (hz : Measurable z) (R : ℝ) (e : (I → ℤ) → ℕ) :
    Measurable (e ∘ grid R ∘ z) := by
  refine (measurable_of_countable e).comp ?_
  exact measurable_pi_lambda _ fun i => (((measurable_pi_apply i).comp hz).div_const R).floor

end Refine

section Unit

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
variable {E : Set A} {x : A} {H : ℝ}
variable {I : Type*} [Fintype I] {Z : ∀ n, (Fin n → A) → I → ℝ}
    {R σ : ℝ} {m : ℕ} {e : (I → ℤ) → ℕ}
/-- A bounded-block perturbation that is tight in probability carries
zero entropy rate at unit precision, conditional on any fixed finite
erasure mask. All statements concern the unmodified iid law. -/
theorem Stable.unit {δ : ℝ} (h : Stable p Z) (hf : E.Finite) (hx : x ∈ E)
    (hδ : 0 < δ) (he : Function.Injective e) (hz : ∀ n, Measurable (Z n)) :
    ∀ᶠ n in atTop,
      entropy (iid p) (maskWord (blank E x) n) ((e ∘ grid 1 ∘ Z n) ∘ takeWord n)
        ≤ n • ENNReal.ofReal δ := by
  obtain ⟨R,hR,hr⟩ := h.coarse hf hx (half_pos hδ) e
  let b := Fintype.card I * (⌈R⌉₊+1:ℝ)
  have h₀ : 0 ≤ b := by unfold b; positivity
  filter_upwards [hr,fixed_fee (b := 2*(b+2) + ListCost.overhead 1) (half_pos hδ)]
    with n hn hh
  have hc := measurable_maskWord (measurable_blank hf x) n
  have ha := measurable_code (hz n) R e
  have hd := (measurable_code (hz n) 1 e).comp (measurable_takeWord n)
  have hb := ha.comp (measurable_takeWord n)
  apply (spend (iid p) hc hd hb).trans
  refine both_fees (hn ha) (le_trans ?_ hh)
  apply ListCost.Small.upper (hc.prodMk hb) hd (show 0 ≤ b+2 by positivity)
  have hl : Short univ ((e ∘ grid 1 ∘ Z n) ∘ takeWord n)
      (fun w => (maskWord (blank E x) n w,((e ∘ grid R ∘ Z n) ∘ takeWord n) w)) b :=
    Short.side (refine_grid (zero_lt_one.trans_le hR) he (Z n ∘ takeWord n))
      Prod.snd (fun _ => rfl)
  exact pay_rare h₀ h₀ MeasurableSet.univ hl hl (by simp)

end Unit

end LocalTest.Masked.Sensitivity
end
